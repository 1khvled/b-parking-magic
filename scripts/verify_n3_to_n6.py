#!/usr/bin/env python3
"""
Exact rational verification of Conjecture 8.1 of Hill-Luo-Trinh-Vindas-Melendez
(arXiv:2607.15503) for all positive integer vectors b = (b_1, ..., b_n) in
dimensions n = 3, 4, 5, 6.

Uses exact symbolic rational arithmetic (SymPy Poly over QQ):
1. Recursively constructs the exact lattice-point polynomial L_n(b_1, ..., b_n)
   from the lattice-slice recursion [HLTV26, Thm. 3.5].
2. Forms the Ehrhart polynomial E_n(t; b) = L_n(t*(b_1 - 1) + 1, t*b_2, ..., t*b_n)
   via the dilation identity [HLTV26, Lemma 5.1] (equivalently substituting
   b_j = c_j + 1 with c_j >= 0).
3. Extracts the magic-basis coefficients mu_{n,i}(c_1, ..., c_n) satisfying
   E_n(t; c+1) = sum_{i=0}^n mu_{n,i}(c) * t^i * (t+1)^{n-i}
   and checks that EVERY monomial in EVERY mu_{n,i}(c) has a strictly positive
   rational coefficient (except mu_{3,3}(0,0,0) = 0 for X_3(1,1,1), where deg h* = 2).
"""
import sympy as sp


def sum_Icc_poly(expr, r_sym, upper_expr):
    """Exact symbolic sum_{r=1}^{upper_expr} expr(r) for polynomial expr in r."""
    p = sp.Poly(sp.expand(expr), r_sym)
    total = sp.Integer(0)
    for (deg,), coeff in p.terms():
        # Faulhaber polynomial: sum_{r=1}^N r^deg
        faul = sp.summation(r_sym**deg, (r_sym, 1, upper_expr))
        total += coeff * faul
    return sp.expand(total)


def build_L_polys(max_n=6):
    r = sp.Symbol("r")
    b = sp.symbols(f"b1:{max_n + 1}")
    L = {1: b[0]}
    for n in range(2, max_n + 1):
        prev = L[n - 1]
        # Term 0: b_1 * L_{n-1}(b_1 + b_2, b_3, ..., b_n)
        subs0 = {b[0]: b[0] + b[1]}
        for j in range(1, n - 1):
            subs0[b[j]] = b[j + 1]
        total = sp.expand(b[0] * prev.subs(subs0, simultaneous=True))
        # Terms k = 2..n: sum_{r=1}^{b_k} L_{n-1}(..., b_{k-1}+b_k-r, b_{k+1}+r, ...)
        for k in range(2, n + 1):
            # 0-indexed: b_{k-2} becomes b_{k-2} + b_{k-1} - r;
            # if k < n, b_{k-1} becomes b_k + r;
            # for j >= k, b_{j-1} becomes b_j
            args = []
            for j in range(n - 1):
                if j < k - 2:
                    args.append(b[j])
                elif j == k - 2:
                    args.append(b[k - 2] + b[k - 1] - r)
                elif j == k - 1:
                    args.append(b[k] + r)
                else:
                    args.append(b[j + 1])
            subs_k = {b[j]: args[j] for j in range(n - 1)}
            integrand = sp.expand(prev.subs(subs_k, simultaneous=True))
            total = sp.expand(total + sum_Icc_poly(integrand, r, b[k - 1]))
        L[n] = total
    return b, L


def magic_coeffs_from_ehrhart(E_expr, t_sym, n):
    """Extract mu_0, ..., mu_n such that E(t) = sum_{i=0}^n mu_i * t^i * (t+1)^{n-i}.
    Substitute u = t/(t+1), so (t+1)^{-n} E(t) = sum_{i=0}^n mu_i u^i,
    i.e., substituting t = u / (1 - u) and multiplying by (1 - u)^n gives sum mu_i u^i.
    """
    u = sp.Symbol("u")
    p_t = sp.Poly(sp.expand(E_expr), t_sym)
    # E(t) = sum_{k=0}^n a_k t^k => (1-u)^n E(u/(1-u)) = sum_{k=0}^n a_k u^k (1-u)^{n-k}
    poly_u = sp.Integer(0)
    for (k,), a_k in p_t.terms():
        poly_u += a_k * (u**k) * ((1 - u) ** (n - k))
    p_u = sp.Poly(sp.expand(poly_u), u)
    return [sp.expand(p_u.nth(i)) for i in range(n + 1)]


def main():
    max_n = 6
    b, L = build_L_polys(max_n)
    t = sp.Symbol("t")
    c = sp.symbols(f"c1:{max_n + 1}")

    # Sanity check against SymCat example X_3(3, 2, 2): E(t) = 172 t^3 + 84 t^2 + 15 t + 1
    E_322 = sp.expand(L[3].subs({b[0]: 2 * t + 1, b[1]: 2 * t, b[2]: 2 * t}))
    assert E_322 == 172 * t**3 + 84 * t**2 + 15 * t + 1, f"Mismatch: {E_322}"
    mu_322 = magic_coeffs_from_ehrhart(E_322, t, 3)
    assert mu_322 == [1, 12, 57, 102], f"Magic mismatch: {mu_322}"
    print("Sanity check X_3(3, 2, 2): E(t) =", E_322, "| magic =", mu_322)

    for n in range(3, max_n + 1):
        # Dilation identity [HLTV26, Lemma 5.1]: E_n(t; b) = L_n(t*(b_1 - 1) + 1, t*b_2, ..., t*b_n)
        # Shift b_j = c_j + 1 (c_j >= 0)
        subs_dil = {b[0]: t * c[0] + 1}
        for j in range(1, n):
            subs_dil[b[j]] = t * (c[j] + 1)
        E_n = sp.expand(L[n].subs(subs_dil))
        mus = magic_coeffs_from_ehrhart(E_n, t, n)
        print(f"\n=== n = {n} (L_{n} has {len(sp.Poly(L[n], *b[:n]).terms())} terms) ===")
        for i, mu_i in enumerate(mus):
            poly = sp.Poly(mu_i, *c[:n], domain="QQ")
            terms = poly.terms()
            neg = [v for _, v in terms if v < 0]
            min_coeff = min(v for _, v in terms)
            const_term = poly.eval([0] * n)
            assert len(neg) == 0, f"Negative coefficient found for n={n}, i={i}!"
            print(
                f"  mu_{n},{i}(c+1): {len(terms):3d} monomials, "
                f"0 negative, min coeff = {min_coeff}, mu(1,...,1) = {const_term}"
            )
    print("\nALL EXACT RATIONAL CERTIFICATES VERIFIED FOR n = 3, 4, 5, 6!")


if __name__ == "__main__":
    main()
