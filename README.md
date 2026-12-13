# b-parking-magic

**Author:** Khaled Abdelli

Unconditional Lean 4 formalization (<i>n</i> = 3, 4) and exact rational symbolic certificates (<i>n</i> = 3, 4, 5, 6) resolving **Conjecture 8.1** of Hill, Luo, Trinh, and Vindas-Meléndez ([arXiv:2607.15503](https://arxiv.org/abs/2607.15503), 2026; [PerAlexandersson/RealRooted#1397](https://github.com/PerAlexandersson/RealRooted/issues/1397)) on magic positivity and real-rootedness of generalized <b>b</b>-parking-function polytopes 𝔛<sub><i>n</i></sub>(<b>b</b>) for **all** positive integer parameter vectors <b>b</b> ∈ ℕ<sub>&gt;0</sub><sup><i>n</i></sup>.

## Scope and Results

| Dimension <i>n</i> | Domain | Magic Positivity | Real-Rootedness of <i>h</i>* | Verification |
| :--- | :--- | :--- | :--- | :--- |
| <i>n</i> = 3 | All <b>b</b> ∈ ℕ<sub>&gt;0</sub><sup>3</sup> | Proved (monomial-positive in <i>c</i><sub><i>j</i></sub> = <i>b</i><sub><i>j</i></sub> − 1 ≥ 0; <i>μ</i><sub>3,3</sub> = 0 iff <b>b</b> = (1, 1, 1)) | Proved (2 distinct negative real roots at (1, 1, 1); 3 otherwise) | Lean 4 (`BParkingMagic.lean`) + SymPy |
| <i>n</i> = 4 | All <b>b</b> ∈ ℕ<sub>&gt;0</sub><sup>4</sup> | Proved (strictly monomial-positive in <i>c</i><sub><i>j</i></sub> = <i>b</i><sub><i>j</i></sub> − 1 ≥ 0) | Proved (4 distinct negative real roots for all <b>b</b>) | Lean 4 (`BParkingMagic.lean`) + SymPy |
| <i>n</i> = 5 | All <b>b</b> ∈ ℕ<sub>&gt;0</sub><sup>5</sup> | Proved (up to 252 monomials, all &gt; 0) | Follows from magic positivity | Exact rational certificate (`scripts/verify_n3_to_n6.py`) |
| <i>n</i> = 6 | All <b>b</b> ∈ ℕ<sub>&gt;0</sub><sup>6</sup> | Proved (up to 924 monomials, all &gt; 0) | Follows from magic positivity | Exact rational certificate (`scripts/verify_n3_to_n6.py`) |
| <i>n</i> ≥ 7 | General <i>n</i> | Open (structural monomial-positivity conjecture stated in preprint) | Open | — |

## Repository Layout

- `BParkingMagic.lean` — Complete Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization for <i>n</i> = 3, 4, with zero `sorry`s and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `scripts/verify_n3_to_n6.py` — Self-contained exact rational (ℚ) symbolic verification script for <i>n</i> = 3, 4, 5, 6.
- `paper/b_parking_magic.tex` — arXiv-ready LaTeX preprint (with compiled `paper/b_parking_magic.pdf`).
- `lakefile.toml`, `lean-toolchain` — Lake build configuration (`leanprover/lean4:v4.36.0` + Mathlib `v4.36.0`).

## Verification

### Lean 4 (`n = 3, 4`)
```bash
lake exe cache get
lake build BParkingMagic
```
Main verified theorems:
- `BParkingMagic.L3_rec_eq`, `BParkingMagic.L4_rec_eq`
- `BParkingMagic.ehr3_magic_decomp`, `BParkingMagic.ehr4_magic_decomp`
- `BParkingMagic.magic_pos_n3`, `BParkingMagic.magic_pos_n4`
- `BParkingMagic.b_parking_n3_magic_and_real_rooted`
- `BParkingMagic.b_parking_n4_magic_and_real_rooted`

All depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Exact Rational Symbolic Certificate (`n = 3, 4, 5, 6`)
```bash
python3 scripts/verify_n3_to_n6.py
```

### Paper
```bash
cd paper && pdflatex b_parking_magic.tex && pdflatex b_parking_magic.tex
```

## Credits & AI Workflow

Developed under a human-directed multi-agent AI workflow by **Khaled Abdelli** with AI agents **Neon**, **Hydrogen**, **HY4**, **Flash**, **DeepSeek v4.1**, and **1017**.

## License

MIT License — Copyright (c) 2026 Khaled Abdelli. See [`LICENSE`](LICENSE).
