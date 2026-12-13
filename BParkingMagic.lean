import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Magic Positivity and Real-Rootedness of Generalized b-Parking-Function Polytopes (n = 3, 4)

This file formalizes a complete, unconditional proof of Conjecture 8.1 of
Hill, Luo, Trinh, and Vindas-Meléndez (arXiv:2607.15503, 2026) in dimensions `n = 3` and `n = 4`
for **all** positive integer parameter vectors `b ∈ ℕ_{>0}^n`:

1. Starting from the exact lattice-slice recursion (`[HLTV26, Theorem 3.5]`) and dilation identity
   (`[HLTV26, Lemma 5.1]`), we prove exact closed-form polynomial formulas for the lattice-point
   counts `L₂`, `L₃`, and `L₄` by induction via Faulhaber power sums.
2. Expressing the Ehrhart polynomials `ehr₃(b, t)` and `ehr₄(b, t)` in the magic basis
   `{t^i (t + 1)^(n - i)}_{i=0}^n` and shifting to `c_j = b_j - 1 ≥ 0`, we prove that every
   magic-basis coefficient `μ_{n,i}(c₁ + 1, ..., cₙ + 1)` is a polynomial in `(c₁, ..., cₙ)` with
   all positive rational coefficients, hence `μ_{n,i}(b) ≥ 0` for all `b ∈ ℕ_{>0}^n`
   (and strictly positive except `μ_{3,3}(1, 1, 1) = 0`).
3. Using the exact `h*`-polynomial expansion `h*(z) = ∑ i, μ_i * B_{n,i}(z)` and the Intermediate
   Value Theorem at the roots of the Eulerian polynomials `A₃(z)` and `A₄(z)`, we prove that
   `h*_{X_3(b)}(z)` has `deg(h*)` strictly distinct negative real roots (2 when `b = (1, 1, 1)` and
   3 for all other `b ∈ ℕ_{>0}^3`) and `h*_{X_4(b)}(z)` has 4 strictly distinct negative real roots
   for every `b ∈ ℕ_{>0}^4`.

Zero `sorry`s; only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace BParkingMagic

open Finset

/-! ## Section 1: Faulhaber Power Sums on `Finset.Icc 1 n` -/

lemma sum_Icc_pow1 (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, (r : ℚ)) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    push_cast
    ring

lemma sum_Icc_pow2 (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, (r : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    push_cast
    ring

lemma sum_Icc_pow3 (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, (r : ℚ) ^ 3) =
      ((n : ℚ) * ((n : ℚ) + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    push_cast
    ring

lemma sum_Icc_cubic (n : ℕ) (a₀ a₁ a₂ a₃ : ℚ) :
    (∑ r ∈ Finset.Icc 1 n, (a₀ + a₁ * (r : ℚ) + a₂ * (r : ℚ) ^ 2 + a₃ * (r : ℚ) ^ 3)) =
      a₀ * (n : ℚ) +
      a₁ * ((n : ℚ) * ((n : ℚ) + 1) / 2) +
      a₂ * ((n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6) +
      a₃ * (((n : ℚ) * ((n : ℚ) + 1) / 2) ^ 2) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, sum_Icc_pow1, sum_Icc_pow2, sum_Icc_pow3, Nat.add_sub_cancel]
  ring

/-! ## Section 2: Lattice-Slice Recursion (`[HLTV26, Theorem 3.5]`) and Exact Closed Forms -/

def L1 (b₁ : ℕ) : ℚ := (b₁ : ℚ)

def L2_rec (b₁ b₂ : ℕ) : ℚ :=
  (b₁ : ℚ) * L1 (b₁ + b₂) +
  ∑ r ∈ Finset.Icc 1 b₂, L1 (b₁ + b₂ - r)

def L2_poly (b₁ b₂ : ℚ) : ℚ :=
  (1 : ℚ) / 2 * b₂^2 + 2 * b₁ * b₂ + b₁^2 - (1 : ℚ) / 2 * b₂

def L3_rec (b₁ b₂ b₃ : ℕ) : ℚ :=
  (b₁ : ℚ) * L2_rec (b₁ + b₂) b₃ +
  ∑ r ∈ Finset.Icc 1 b₂, L2_rec (b₁ + b₂ - r) (b₃ + r) +
  ∑ r ∈ Finset.Icc 1 b₃, L2_rec b₁ (b₂ + b₃ - r)

def L3_poly (b₁ b₂ b₃ : ℚ) : ℚ :=
  (1 : ℚ) / 6 * b₃^3 + b₂ * b₃^2 + 2 * b₂^2 * b₃ + (5 : ℚ) / 6 * b₂^3 + (3 : ℚ) / 2 * b₁ * b₃^2 + 6 * b₁ * b₂ * b₃ + 3 * b₁ * b₂^2 + 3 * b₁^2 * b₃ + 3 * b₁^2 * b₂ + b₁^3 - (1 : ℚ) / 2 * b₃^2 - 2 * b₂ * b₃ - (1 : ℚ) / 2 * b₂^2 - (3 : ℚ) / 2 * b₁ * b₃ + (1 : ℚ) / 3 * b₃ - (1 : ℚ) / 3 * b₂

def L4_rec (b₁ b₂ b₃ b₄ : ℕ) : ℚ :=
  (b₁ : ℚ) * L3_rec (b₁ + b₂) b₃ b₄ +
  ∑ r ∈ Finset.Icc 1 b₂, L3_rec (b₁ + b₂ - r) (b₃ + r) b₄ +
  ∑ r ∈ Finset.Icc 1 b₃, L3_rec b₁ (b₂ + b₃ - r) (b₄ + r) +
  ∑ r ∈ Finset.Icc 1 b₄, L3_rec b₁ b₂ (b₃ + b₄ - r)

def L4_poly (b₁ b₂ b₃ b₄ : ℚ) : ℚ :=
  (1 : ℚ) / 24 * b₄^4 + (1 : ℚ) / 3 * b₃ * b₄^3 + b₃^2 * b₄^2 + (4 : ℚ) / 3 * b₃^3 * b₄ + (1 : ℚ) / 2 * b₃^4 + (1 : ℚ) / 2 * b₂ * b₄^3 + 3 * b₂ * b₃ * b₄^2 + 6 * b₂ * b₃^2 * b₄ + (8 : ℚ) / 3 * b₂ * b₃^3 + (9 : ℚ) / 4 * b₂^2 * b₄^2 + 9 * b₂^2 * b₃ * b₄ + 5 * b₂^2 * b₃^2 + (7 : ℚ) / 2 * b₂^3 * b₄ + (11 : ℚ) / 3 * b₂^3 * b₃ + (23 : ℚ) / 24 * b₂^4 + (2 : ℚ) / 3 * b₁ * b₄^3 + 4 * b₁ * b₃ * b₄^2 + 8 * b₁ * b₃^2 * b₄ + (10 : ℚ) / 3 * b₁ * b₃^3 + 6 * b₁ * b₂ * b₄^2 + 24 * b₁ * b₂ * b₃ * b₄ + 12 * b₁ * b₂ * b₃^2 + 12 * b₁ * b₂^2 * b₄ + 12 * b₁ * b₂^2 * b₃ + 4 * b₁ * b₂^3 + 3 * b₁^2 * b₄^2 + 12 * b₁^2 * b₃ * b₄ + 6 * b₁^2 * b₃^2 + 12 * b₁^2 * b₂ * b₄ + 12 * b₁^2 * b₂ * b₃ + 6 * b₁^2 * b₂^2 + 4 * b₁^3 * b₄ + 4 * b₁^3 * b₃ + 4 * b₁^3 * b₂ + b₁^4 - (1 : ℚ) / 4 * b₄^3 - (3 : ℚ) / 2 * b₃ * b₄^2 - 3 * b₃^2 * b₄ - b₃^3 - (9 : ℚ) / 4 * b₂ * b₄^2 - 9 * b₂ * b₃ * b₄ - 3 * b₂ * b₃^2 - (15 : ℚ) / 4 * b₂^2 * b₄ - (3 : ℚ) / 2 * b₂^2 * b₃ - (1 : ℚ) / 4 * b₂^3 - 2 * b₁ * b₄^2 - 8 * b₁ * b₃ * b₄ - 2 * b₁ * b₃^2 - 6 * b₁ * b₂ * b₄ - 3 * b₁^2 * b₄ + (11 : ℚ) / 24 * b₄^2 + (11 : ℚ) / 6 * b₃ * b₄ + (3 : ℚ) / 4 * b₂ * b₄ - (11 : ℚ) / 6 * b₂ * b₃ - (11 : ℚ) / 24 * b₂^2 + (4 : ℚ) / 3 * b₁ * b₄ - (4 : ℚ) / 3 * b₁ * b₃ - (1 : ℚ) / 4 * b₄ + (1 : ℚ) / 2 * b₃ - (1 : ℚ) / 4 * b₂

theorem L2_rec_eq (b₁ b₂ : ℕ) :
    L2_rec b₁ b₂ = L2_poly (b₁ : ℚ) (b₂ : ℚ) := by
  unfold L2_rec L1 L2_poly
  have hsum :
      (∑ r ∈ Finset.Icc 1 b₂, ((b₁ + b₂ - r : ℕ) : ℚ)) =
      ∑ r ∈ Finset.Icc 1 b₂, (((b₁ : ℚ) + (b₂ : ℚ)) + (-1 : ℚ) * (r : ℚ) + 0 * (r : ℚ)^2 + 0 * (r : ℚ)^3) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hle : r ≤ b₁ + b₂ := by have := (Finset.mem_Icc.mp hr).2; omega
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hsum, sum_Icc_cubic]; push_cast; ring

theorem L3_rec_eq (b₁ b₂ b₃ : ℕ) :
    L3_rec b₁ b₂ b₃ = L3_poly (b₁ : ℚ) (b₂ : ℚ) (b₃ : ℚ) := by
  unfold L3_rec
  simp only [L2_rec_eq]
  have h1 :
      (∑ r ∈ Finset.Icc 1 b₂, L2_poly ((b₁ + b₂ - r : ℕ) : ℚ) ((b₃ + r : ℕ) : ℚ)) =
      ∑ r ∈ Finset.Icc 1 b₂,
        (((1 : ℚ) / 2 * (b₃ : ℚ)^2 + 2 * (b₂ : ℚ) * (b₃ : ℚ) + (b₂ : ℚ)^2 + 2 * (b₁ : ℚ) * (b₃ : ℚ) + 2 * (b₁ : ℚ) * (b₂ : ℚ) + (b₁ : ℚ)^2 - (1 : ℚ) / 2 * (b₃ : ℚ)) +
         (-(b₃ : ℚ) - (1 : ℚ) / 2) * (r : ℚ) +
         (-(1 : ℚ) / 2) * (r : ℚ)^2 +
         (0) * (r : ℚ)^3) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hle : r ≤ b₁ + b₂ := by have := (Finset.mem_Icc.mp hr).2; omega
    rw [Nat.cast_sub hle]; unfold L2_poly; push_cast; ring
  have h2 :
      (∑ r ∈ Finset.Icc 1 b₃, L2_poly (b₁ : ℚ) ((b₂ + b₃ - r : ℕ) : ℚ)) =
      ∑ r ∈ Finset.Icc 1 b₃,
        (((1 : ℚ) / 2 * (b₃ : ℚ)^2 + (b₂ : ℚ) * (b₃ : ℚ) + (1 : ℚ) / 2 * (b₂ : ℚ)^2 + 2 * (b₁ : ℚ) * (b₃ : ℚ) + 2 * (b₁ : ℚ) * (b₂ : ℚ) + (b₁ : ℚ)^2 - (1 : ℚ) / 2 * (b₃ : ℚ) - (1 : ℚ) / 2 * (b₂ : ℚ)) +
         (-(b₃ : ℚ) - (b₂ : ℚ) - 2 * (b₁ : ℚ) + (1 : ℚ) / 2) * (r : ℚ) +
         ((1 : ℚ) / 2) * (r : ℚ)^2 +
         (0) * (r : ℚ)^3) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hle : r ≤ b₂ + b₃ := by have := (Finset.mem_Icc.mp hr).2; omega
    rw [Nat.cast_sub hle]; unfold L2_poly; push_cast; ring
  rw [h1, h2, sum_Icc_cubic, sum_Icc_cubic]
  unfold L2_poly L3_poly; push_cast; ring

theorem L4_rec_eq (b₁ b₂ b₃ b₄ : ℕ) :
    L4_rec b₁ b₂ b₃ b₄ = L4_poly (b₁ : ℚ) (b₂ : ℚ) (b₃ : ℚ) (b₄ : ℚ) := by
  unfold L4_rec
  simp only [L3_rec_eq]
  have h1 :
      (∑ r ∈ Finset.Icc 1 b₂, L3_poly ((b₁ + b₂ - r : ℕ) : ℚ) ((b₃ + r : ℕ) : ℚ) (b₄ : ℚ)) =
      ∑ r ∈ Finset.Icc 1 b₂,
        (((1 : ℚ) / 6 * (b₄ : ℚ)^3 + (b₃ : ℚ) * (b₄ : ℚ)^2 + 2 * (b₃ : ℚ)^2 * (b₄ : ℚ) + (5 : ℚ) / 6 * (b₃ : ℚ)^3 + (3 : ℚ) / 2 * (b₂ : ℚ) * (b₄ : ℚ)^2 + 6 * (b₂ : ℚ) * (b₃ : ℚ) * (b₄ : ℚ) + 3 * (b₂ : ℚ) * (b₃ : ℚ)^2 + 3 * (b₂ : ℚ)^2 * (b₄ : ℚ) + 3 * (b₂ : ℚ)^2 * (b₃ : ℚ) + (b₂ : ℚ)^3 + (3 : ℚ) / 2 * (b₁ : ℚ) * (b₄ : ℚ)^2 + 6 * (b₁ : ℚ) * (b₃ : ℚ) * (b₄ : ℚ) + 3 * (b₁ : ℚ) * (b₃ : ℚ)^2 + 6 * (b₁ : ℚ) * (b₂ : ℚ) * (b₄ : ℚ) + 6 * (b₁ : ℚ) * (b₂ : ℚ) * (b₃ : ℚ) + 3 * (b₁ : ℚ) * (b₂ : ℚ)^2 + 3 * (b₁ : ℚ)^2 * (b₄ : ℚ) + 3 * (b₁ : ℚ)^2 * (b₃ : ℚ) + 3 * (b₁ : ℚ)^2 * (b₂ : ℚ) + (b₁ : ℚ)^3 - (1 : ℚ) / 2 * (b₄ : ℚ)^2 - 2 * (b₃ : ℚ) * (b₄ : ℚ) - (1 : ℚ) / 2 * (b₃ : ℚ)^2 - (3 : ℚ) / 2 * (b₂ : ℚ) * (b₄ : ℚ) - (3 : ℚ) / 2 * (b₁ : ℚ) * (b₄ : ℚ) + (1 : ℚ) / 3 * (b₄ : ℚ) - (1 : ℚ) / 3 * (b₃ : ℚ)) +
         (-(1 : ℚ) / 2 * (b₄ : ℚ)^2 - 2 * (b₃ : ℚ) * (b₄ : ℚ) - (1 : ℚ) / 2 * (b₃ : ℚ)^2 - (1 : ℚ) / 2 * (b₄ : ℚ) - (b₃ : ℚ) - (1 : ℚ) / 3) * (r : ℚ) +
         (-(b₄ : ℚ) - (1 : ℚ) / 2 * (b₃ : ℚ) - (1 : ℚ) / 2) * (r : ℚ)^2 +
         (-(1 : ℚ) / 6) * (r : ℚ)^3) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hle : r ≤ b₁ + b₂ := by have := (Finset.mem_Icc.mp hr).2; omega
    rw [Nat.cast_sub hle]; unfold L3_poly; push_cast; ring
  have h2 :
      (∑ r ∈ Finset.Icc 1 b₃, L3_poly (b₁ : ℚ) ((b₂ + b₃ - r : ℕ) : ℚ) ((b₄ + r : ℕ) : ℚ)) =
      ∑ r ∈ Finset.Icc 1 b₃,
        (((1 : ℚ) / 6 * (b₄ : ℚ)^3 + (b₃ : ℚ) * (b₄ : ℚ)^2 + 2 * (b₃ : ℚ)^2 * (b₄ : ℚ) + (5 : ℚ) / 6 * (b₃ : ℚ)^3 + (b₂ : ℚ) * (b₄ : ℚ)^2 + 4 * (b₂ : ℚ) * (b₃ : ℚ) * (b₄ : ℚ) + (5 : ℚ) / 2 * (b₂ : ℚ) * (b₃ : ℚ)^2 + 2 * (b₂ : ℚ)^2 * (b₄ : ℚ) + (5 : ℚ) / 2 * (b₂ : ℚ)^2 * (b₃ : ℚ) + (5 : ℚ) / 6 * (b₂ : ℚ)^3 + (3 : ℚ) / 2 * (b₁ : ℚ) * (b₄ : ℚ)^2 + 6 * (b₁ : ℚ) * (b₃ : ℚ) * (b₄ : ℚ) + 3 * (b₁ : ℚ) * (b₃ : ℚ)^2 + 6 * (b₁ : ℚ) * (b₂ : ℚ) * (b₄ : ℚ) + 6 * (b₁ : ℚ) * (b₂ : ℚ) * (b₃ : ℚ) + 3 * (b₁ : ℚ) * (b₂ : ℚ)^2 + 3 * (b₁ : ℚ)^2 * (b₄ : ℚ) + 3 * (b₁ : ℚ)^2 * (b₃ : ℚ) + 3 * (b₁ : ℚ)^2 * (b₂ : ℚ) + (b₁ : ℚ)^3 - (1 : ℚ) / 2 * (b₄ : ℚ)^2 - 2 * (b₃ : ℚ) * (b₄ : ℚ) - (1 : ℚ) / 2 * (b₃ : ℚ)^2 - 2 * (b₂ : ℚ) * (b₄ : ℚ) - (b₂ : ℚ) * (b₃ : ℚ) - (1 : ℚ) / 2 * (b₂ : ℚ)^2 - (3 : ℚ) / 2 * (b₁ : ℚ) * (b₄ : ℚ) + (1 : ℚ) / 3 * (b₄ : ℚ) - (1 : ℚ) / 3 * (b₃ : ℚ) - (1 : ℚ) / 3 * (b₂ : ℚ)) +
         (-(1 : ℚ) / 2 * (b₄ : ℚ)^2 - 2 * (b₃ : ℚ) * (b₄ : ℚ) - (1 : ℚ) / 2 * (b₃ : ℚ)^2 - 2 * (b₂ : ℚ) * (b₄ : ℚ) - (b₂ : ℚ) * (b₃ : ℚ) - (1 : ℚ) / 2 * (b₂ : ℚ)^2 - 3 * (b₁ : ℚ) * (b₄ : ℚ) + (b₄ : ℚ) - (b₃ : ℚ) - (b₂ : ℚ) - (3 : ℚ) / 2 * (b₁ : ℚ) + (2 : ℚ) / 3) * (r : ℚ) +
         ((1 : ℚ) / 2 * (b₄ : ℚ) - (1 : ℚ) / 2 * (b₃ : ℚ) - (1 : ℚ) / 2 * (b₂ : ℚ) - (3 : ℚ) / 2 * (b₁ : ℚ) + 1) * (r : ℚ)^2 +
         ((1 : ℚ) / 3) * (r : ℚ)^3) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hle : r ≤ b₂ + b₃ := by have := (Finset.mem_Icc.mp hr).2; omega
    rw [Nat.cast_sub hle]; unfold L3_poly; push_cast; ring
  have h3 :
      (∑ r ∈ Finset.Icc 1 b₄, L3_poly (b₁ : ℚ) (b₂ : ℚ) ((b₃ + b₄ - r : ℕ) : ℚ)) =
      ∑ r ∈ Finset.Icc 1 b₄,
        (((1 : ℚ) / 6 * (b₄ : ℚ)^3 + (1 : ℚ) / 2 * (b₃ : ℚ) * (b₄ : ℚ)^2 + (1 : ℚ) / 2 * (b₃ : ℚ)^2 * (b₄ : ℚ) + (1 : ℚ) / 6 * (b₃ : ℚ)^3 + (b₂ : ℚ) * (b₄ : ℚ)^2 + 2 * (b₂ : ℚ) * (b₃ : ℚ) * (b₄ : ℚ) + (b₂ : ℚ) * (b₃ : ℚ)^2 + 2 * (b₂ : ℚ)^2 * (b₄ : ℚ) + 2 * (b₂ : ℚ)^2 * (b₃ : ℚ) + (5 : ℚ) / 6 * (b₂ : ℚ)^3 + (3 : ℚ) / 2 * (b₁ : ℚ) * (b₄ : ℚ)^2 + 3 * (b₁ : ℚ) * (b₃ : ℚ) * (b₄ : ℚ) + (3 : ℚ) / 2 * (b₁ : ℚ) * (b₃ : ℚ)^2 + 6 * (b₁ : ℚ) * (b₂ : ℚ) * (b₄ : ℚ) + 6 * (b₁ : ℚ) * (b₂ : ℚ) * (b₃ : ℚ) + 3 * (b₁ : ℚ) * (b₂ : ℚ)^2 + 3 * (b₁ : ℚ)^2 * (b₄ : ℚ) + 3 * (b₁ : ℚ)^2 * (b₃ : ℚ) + 3 * (b₁ : ℚ)^2 * (b₂ : ℚ) + (b₁ : ℚ)^3 - (1 : ℚ) / 2 * (b₄ : ℚ)^2 - (b₃ : ℚ) * (b₄ : ℚ) - (1 : ℚ) / 2 * (b₃ : ℚ)^2 - 2 * (b₂ : ℚ) * (b₄ : ℚ) - 2 * (b₂ : ℚ) * (b₃ : ℚ) - (1 : ℚ) / 2 * (b₂ : ℚ)^2 - (3 : ℚ) / 2 * (b₁ : ℚ) * (b₄ : ℚ) - (3 : ℚ) / 2 * (b₁ : ℚ) * (b₃ : ℚ) + (1 : ℚ) / 3 * (b₄ : ℚ) + (1 : ℚ) / 3 * (b₃ : ℚ) - (1 : ℚ) / 3 * (b₂ : ℚ)) +
         (-(1 : ℚ) / 2 * (b₄ : ℚ)^2 - (b₃ : ℚ) * (b₄ : ℚ) - (1 : ℚ) / 2 * (b₃ : ℚ)^2 - 2 * (b₂ : ℚ) * (b₄ : ℚ) - 2 * (b₂ : ℚ) * (b₃ : ℚ) - 2 * (b₂ : ℚ)^2 - 3 * (b₁ : ℚ) * (b₄ : ℚ) - 3 * (b₁ : ℚ) * (b₃ : ℚ) - 6 * (b₁ : ℚ) * (b₂ : ℚ) - 3 * (b₁ : ℚ)^2 + (b₄ : ℚ) + (b₃ : ℚ) + 2 * (b₂ : ℚ) + (3 : ℚ) / 2 * (b₁ : ℚ) - (1 : ℚ) / 3) * (r : ℚ) +
         ((1 : ℚ) / 2 * (b₄ : ℚ) + (1 : ℚ) / 2 * (b₃ : ℚ) + (b₂ : ℚ) + (3 : ℚ) / 2 * (b₁ : ℚ) - (1 : ℚ) / 2) * (r : ℚ)^2 +
         (-(1 : ℚ) / 6) * (r : ℚ)^3) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hle : r ≤ b₃ + b₄ := by have := (Finset.mem_Icc.mp hr).2; omega
    rw [Nat.cast_sub hle]; unfold L3_poly; push_cast; ring
  rw [h1, h2, h3, sum_Icc_cubic, sum_Icc_cubic, sum_Icc_cubic]
  unfold L3_poly L4_poly; push_cast; ring

/-! ## Section 3: Magic-Basis Decomposition & Positivity (`n = 3` and `n = 4`) -/

def ehr3 (b₁ b₂ b₃ t : ℚ) : ℚ :=
  L3_poly (1 + t * (b₁ - 1)) (t * b₂) (t * b₃)

theorem ehr3_eq_L3_rec (b₁ b₂ b₃ t : ℕ) (hb₁ : 1 ≤ b₁) :
    L3_rec (1 + t * (b₁ - 1)) (t * b₂) (t * b₃) = ehr3 (b₁ : ℚ) (b₂ : ℚ) (b₃ : ℚ) (t : ℚ) := by
  rw [L3_rec_eq]; unfold ehr3
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hb₁, Nat.cast_one, Nat.cast_mul, Nat.cast_mul]

def ehr4 (b₁ b₂ b₃ b₄ t : ℚ) : ℚ :=
  L4_poly (1 + t * (b₁ - 1)) (t * b₂) (t * b₃) (t * b₄)

theorem ehr4_eq_L4_rec (b₁ b₂ b₃ b₄ t : ℕ) (hb₁ : 1 ≤ b₁) :
    L4_rec (1 + t * (b₁ - 1)) (t * b₂) (t * b₃) (t * b₄) =
      ehr4 (b₁ : ℚ) (b₂ : ℚ) (b₃ : ℚ) (b₄ : ℚ) (t : ℚ) := by
  rw [L4_rec_eq]; unfold ehr4
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hb₁, Nat.cast_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]

def mu3_0 (_c₁ _c₂ _c₃ : ℚ) : ℚ :=
  1

def mu3_1 (c₁ c₂ c₃ : ℚ) : ℚ :=
  (11 : ℚ) / 6 * c₃ + (8 : ℚ) / 3 * c₂ + 3 * c₁ + (3 : ℚ) / 2

def mu3_2 (c₁ c₂ c₃ : ℚ) : ℚ :=
  c₃^2 + 4 * c₂ * c₃ + (5 : ℚ) / 2 * c₂^2 + (9 : ℚ) / 2 * c₁ * c₃ + 6 * c₁ * c₂ + 3 * c₁^2 + (7 : ℚ) / 3 * c₃ + (11 : ℚ) / 3 * c₂ + (9 : ℚ) / 2 * c₁ + (3 : ℚ) / 2

def mu3_3 (c₁ c₂ c₃ : ℚ) : ℚ :=
  (1 : ℚ) / 6 * c₃^3 + c₂ * c₃^2 + 2 * c₂^2 * c₃ + (5 : ℚ) / 6 * c₂^3 + (3 : ℚ) / 2 * c₁ * c₃^2 + 6 * c₁ * c₂ * c₃ + 3 * c₁ * c₂^2 + 3 * c₁^2 * c₃ + 3 * c₁^2 * c₂ + c₁^3 + (1 : ℚ) / 2 * c₃^2 + 2 * c₂ * c₃ + 2 * c₂^2 + (9 : ℚ) / 2 * c₁ * c₃ + 6 * c₁ * c₂ + 3 * c₁^2 + (1 : ℚ) / 3 * c₃ + (7 : ℚ) / 6 * c₂ + 3 * c₁

theorem ehr3_magic_decomp (c₁ c₂ c₃ t : ℚ) :
    ehr3 (c₁ + 1) (c₂ + 1) (c₃ + 1) t =
      mu3_0 c₁ c₂ c₃ * (t + 1) ^ 3 +
      mu3_1 c₁ c₂ c₃ * t * (t + 1) ^ 2 +
      mu3_2 c₁ c₂ c₃ * t ^ 2 * (t + 1) +
      mu3_3 c₁ c₂ c₃ * t ^ 3 := by
  unfold ehr3 L3_poly mu3_0 mu3_1 mu3_2 mu3_3
  ring

theorem magic_pos_n3 (c₁ c₂ c₃ : ℚ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) :
    0 < mu3_0 c₁ c₂ c₃ ∧ 0 < mu3_1 c₁ c₂ c₃ ∧ 0 < mu3_2 c₁ c₂ c₃ ∧ 0 ≤ mu3_3 c₁ c₂ c₃ := by
  unfold mu3_0 mu3_1 mu3_2 mu3_3
  refine ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem mu3_3_pos_of_ne_zero (c₁ c₂ c₃ : ℚ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (hne : 0 < c₁ ∨ 0 < c₂ ∨ 0 < c₃) : 0 < mu3_3 c₁ c₂ c₃ := by
  unfold mu3_3
  rcases hne with h | h | h <;> positivity

def mu4_0 (_c₁ _c₂ _c₃ _c₄ : ℚ) : ℚ :=
  1

def mu4_1 (c₁ c₂ c₃ c₄ : ℚ) : ℚ :=
  (25 : ℚ) / 12 * c₄ + (19 : ℚ) / 6 * c₃ + (15 : ℚ) / 4 * c₂ + 4 * c₁ + 5

def mu4_2 (c₁ c₂ c₃ c₄ : ℚ) : ℚ :=
  (35 : ℚ) / 24 * c₄^2 + (35 : ℚ) / 6 * c₃ * c₄ + 4 * c₃^2 + (27 : ℚ) / 4 * c₂ * c₄ + (61 : ℚ) / 6 * c₂ * c₃ + (133 : ℚ) / 24 * c₂^2 + (22 : ℚ) / 3 * c₁ * c₄ + (32 : ℚ) / 3 * c₁ * c₃ + 12 * c₁ * c₂ + 6 * c₁^2 + (37 : ℚ) / 4 * c₄ + (29 : ℚ) / 2 * c₃ + (67 : ℚ) / 4 * c₂ + 18 * c₁ + (51 : ℚ) / 4

def mu4_3 (c₁ c₂ c₃ c₄ : ℚ) : ℚ :=
  (5 : ℚ) / 12 * c₄^3 + (5 : ℚ) / 2 * c₃ * c₄^2 + 5 * c₃^2 * c₄ + (7 : ℚ) / 3 * c₃^3 + (15 : ℚ) / 4 * c₂ * c₄^2 + 15 * c₂ * c₃ * c₄ + 9 * c₂ * c₃^2 + (33 : ℚ) / 4 * c₂^2 * c₄ + (21 : ℚ) / 2 * c₂^2 * c₃ + (15 : ℚ) / 4 * c₂^3 + 4 * c₁ * c₄^2 + 16 * c₁ * c₃ * c₄ + 10 * c₁ * c₃^2 + 18 * c₁ * c₂ * c₄ + 24 * c₁ * c₂ * c₃ + 12 * c₁ * c₂^2 + 9 * c₁^2 * c₄ + 12 * c₁^2 * c₃ + 12 * c₁^2 * c₂ + 4 * c₁^3 + (55 : ℚ) / 12 * c₄^2 + (55 : ℚ) / 3 * c₃ * c₄ + 13 * c₃^2 + (51 : ℚ) / 2 * c₂ * c₄ + (101 : ℚ) / 3 * c₂ * c₃ + (227 : ℚ) / 12 * c₂^2 + (82 : ℚ) / 3 * c₁ * c₄ + (116 : ℚ) / 3 * c₁ * c₃ + 42 * c₁ * c₂ + 21 * c₁^2 + (69 : ℚ) / 4 * c₄ + (49 : ℚ) / 2 * c₃ + (127 : ℚ) / 4 * c₂ + 36 * c₁ + 16

def mu4_4 (c₁ c₂ c₃ c₄ : ℚ) : ℚ :=
  (1 : ℚ) / 24 * c₄^4 + (1 : ℚ) / 3 * c₃ * c₄^3 + c₃^2 * c₄^2 + (4 : ℚ) / 3 * c₃^3 * c₄ + (1 : ℚ) / 2 * c₃^4 + (1 : ℚ) / 2 * c₂ * c₄^3 + 3 * c₂ * c₃ * c₄^2 + 6 * c₂ * c₃^2 * c₄ + (8 : ℚ) / 3 * c₂ * c₃^3 + (9 : ℚ) / 4 * c₂^2 * c₄^2 + 9 * c₂^2 * c₃ * c₄ + 5 * c₂^2 * c₃^2 + (7 : ℚ) / 2 * c₂^3 * c₄ + (11 : ℚ) / 3 * c₂^3 * c₃ + (23 : ℚ) / 24 * c₂^4 + (2 : ℚ) / 3 * c₁ * c₄^3 + 4 * c₁ * c₃ * c₄^2 + 8 * c₁ * c₃^2 * c₄ + (10 : ℚ) / 3 * c₁ * c₃^3 + 6 * c₁ * c₂ * c₄^2 + 24 * c₁ * c₂ * c₃ * c₄ + 12 * c₁ * c₂ * c₃^2 + 12 * c₁ * c₂^2 * c₄ + 12 * c₁ * c₂^2 * c₃ + 4 * c₁ * c₂^3 + 3 * c₁^2 * c₄^2 + 12 * c₁^2 * c₃ * c₄ + 6 * c₁^2 * c₃^2 + 12 * c₁^2 * c₂ * c₄ + 12 * c₁^2 * c₂ * c₃ + 6 * c₁^2 * c₂^2 + 4 * c₁^3 * c₄ + 4 * c₁^3 * c₃ + 4 * c₁^3 * c₂ + c₁^4 + (7 : ℚ) / 12 * c₄^3 + (7 : ℚ) / 2 * c₃ * c₄^2 + 7 * c₃^2 * c₄ + (11 : ℚ) / 3 * c₃^3 + (21 : ℚ) / 4 * c₂ * c₄^2 + 21 * c₂ * c₃ * c₄ + 15 * c₂ * c₃^2 + (63 : ℚ) / 4 * c₂^2 * c₄ + (39 : ℚ) / 2 * c₂^2 * c₃ + (29 : ℚ) / 4 * c₂^3 + 8 * c₁ * c₄^2 + 32 * c₁ * c₃ * c₄ + 20 * c₁ * c₃^2 + 42 * c₁ * c₂ * c₄ + 48 * c₁ * c₂ * c₃ + 24 * c₁ * c₂^2 + 21 * c₁^2 * c₄ + 24 * c₁^2 * c₃ + 24 * c₁^2 * c₂ + 8 * c₁^3 + (71 : ℚ) / 24 * c₄^2 + (71 : ℚ) / 6 * c₃ * c₄ + 10 * c₃^2 + (75 : ℚ) / 4 * c₂ * c₄ + (169 : ℚ) / 6 * c₂ * c₃ + (457 : ℚ) / 24 * c₂^2 + (94 : ℚ) / 3 * c₁ * c₄ + (122 : ℚ) / 3 * c₁ * c₃ + 48 * c₁ * c₂ + 24 * c₁^2 + (77 : ℚ) / 12 * c₄ + (71 : ℚ) / 6 * c₃ + (71 : ℚ) / 4 * c₂ + 28 * c₁ + 5

theorem ehr4_magic_decomp (c₁ c₂ c₃ c₄ t : ℚ) :
    ehr4 (c₁ + 1) (c₂ + 1) (c₃ + 1) (c₄ + 1) t =
      mu4_0 c₁ c₂ c₃ c₄ * (t + 1) ^ 4 +
      mu4_1 c₁ c₂ c₃ c₄ * t * (t + 1) ^ 3 +
      mu4_2 c₁ c₂ c₃ c₄ * t ^ 2 * (t + 1) ^ 2 +
      mu4_3 c₁ c₂ c₃ c₄ * t ^ 3 * (t + 1) +
      mu4_4 c₁ c₂ c₃ c₄ * t ^ 4 := by
  unfold ehr4 L4_poly mu4_0 mu4_1 mu4_2 mu4_3 mu4_4
  ring

theorem magic_pos_n4 (c₁ c₂ c₃ c₄ : ℚ)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄) :
    0 < mu4_0 c₁ c₂ c₃ c₄ ∧ 0 < mu4_1 c₁ c₂ c₃ c₄ ∧ 0 < mu4_2 c₁ c₂ c₃ c₄ ∧
    0 < mu4_3 c₁ c₂ c₃ c₄ ∧ 0 < mu4_4 c₁ c₂ c₃ c₄ := by
  unfold mu4_0 mu4_1 mu4_2 mu4_3 mu4_4
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-! ## Section 4: Real-Rootedness of the `h*`-Polynomials (`n = 3` and `n = 4`) -/

def hstar3 (μ₀ μ₁ μ₂ μ₃ z : ℝ) : ℝ :=
  μ₀ * (1 + 4 * z + z ^ 2) +
  μ₁ * (4 * z + 2 * z ^ 2) +
  μ₂ * (2 * z + 4 * z ^ 2) +
  μ₃ * (z + 4 * z ^ 2 + z ^ 3)

theorem hstar3_ehrhart_coeffs (μ₀ μ₁ μ₂ μ₃ : ℝ) :
    let E : ℝ → ℝ := fun t => μ₀ * (t + 1)^3 + μ₁ * t * (t + 1)^2 + μ₂ * t^2 * (t + 1) + μ₃ * t^3
    (E 0) = μ₀ ∧
    (E 1 - 4 * E 0) = 4 * μ₀ + 4 * μ₁ + 2 * μ₂ + μ₃ ∧
    (E 2 - 4 * E 1 + 6 * E 0) = μ₀ + 2 * μ₁ + 4 * μ₂ + 4 * μ₃ ∧
    (E 3 - 4 * E 2 + 6 * E 1 - 4 * E 0) = μ₃ := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- When `μ₃ = 0` (i.e. `b = (1, 1, 1)`), `hstar3` has degree 2 and 2 strictly distinct negative roots. -/
theorem hstar3_two_distinct_neg_roots_of_mu3_zero (μ₀ μ₁ μ₂ : ℝ)
    (h₀ : 0 < μ₀) (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) :
    ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧
      hstar3 μ₀ μ₁ μ₂ 0 r₁ = 0 ∧
      hstar3 μ₀ μ₁ μ₂ 0 r₂ = 0 := by
  have hcont : Continuous (hstar3 μ₀ μ₁ μ₂ 0) := by unfold hstar3; fun_prop
  set s := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : (1 : ℝ) < s := by nlinarith
  have hs_lt : s < 2 := by nlinarith
  set a := -2 - s
  set b := -2 + s
  have hab : a < b := by linarith
  have hb0 : b < 0 := by linarith
  have h_zero : 0 < hstar3 μ₀ μ₁ μ₂ 0 0 := by unfold hstar3; linarith
  have h_b : hstar3 μ₀ μ₁ μ₂ 0 b < 0 := by
    unfold hstar3
    have hA : 1 + 4 * b + b ^ 2 = 0 := by dsimp [b]; nlinarith
    have h1b : 4 * b + 2 * b ^ 2 < 0 := by dsimp [b]; nlinarith
    have h2b : 2 * b + 4 * b ^ 2 < 0 := by dsimp [b]; nlinarith
    rw [hA]; nlinarith
  have h_a : 0 < hstar3 μ₀ μ₁ μ₂ 0 a := by
    unfold hstar3
    have hA : 1 + 4 * a + a ^ 2 = 0 := by dsimp [a]; nlinarith
    have h1a : 0 < 4 * a + 2 * a ^ 2 := by dsimp [a]; nlinarith
    have h2a : 0 < 2 * a + 4 * a ^ 2 := by dsimp [a]; nlinarith
    rw [hA]; nlinarith
  have ⟨r₁, hr₁_mem, hr₁_zero⟩ := intermediate_value_Icc' (le_of_lt hab) hcont.continuousOn ⟨le_of_lt h_b, le_of_lt h_a⟩
  have ⟨r₂, hr₂_mem, hr₂_zero⟩ := intermediate_value_Icc (le_of_lt hb0) hcont.continuousOn ⟨le_of_lt h_b, le_of_lt h_zero⟩
  refine ⟨r₁, r₂, ?_, ?_, hr₁_zero, hr₂_zero⟩
  · have h1 := lt_of_le_of_ne hr₁_mem.2 (fun h => by rw [h] at hr₁_zero; linarith)
    have h2 := lt_of_le_of_ne hr₂_mem.1 (fun h => by rw [← h] at hr₂_zero; linarith)
    linarith
  · exact lt_of_le_of_ne hr₂_mem.2 (fun h => by rw [h] at hr₂_zero; linarith)

/-- When `μ₃ > 0` (all `b ≠ (1, 1, 1)`), `hstar3` has degree 3 and 3 strictly distinct negative roots. -/
theorem hstar3_three_distinct_neg_roots (μ₀ μ₁ μ₂ μ₃ : ℝ)
    (h₀ : 0 < μ₀) (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) (h₃ : 0 < μ₃) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < 0 ∧
      hstar3 μ₀ μ₁ μ₂ μ₃ r₁ = 0 ∧
      hstar3 μ₀ μ₁ μ₂ μ₃ r₂ = 0 ∧
      hstar3 μ₀ μ₁ μ₂ μ₃ r₃ = 0 := by
  have hcont : Continuous (hstar3 μ₀ μ₁ μ₂ μ₃) := by
    unfold hstar3; fun_prop
  set s := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : (1 : ℝ) < s := by nlinarith
  have hs_lt : s < 2 := by nlinarith
  set a := -2 - s
  set b := -2 + s
  have hab : a < b := by linarith
  have hb0 : b < 0 := by linarith
  have h_zero : 0 < hstar3 μ₀ μ₁ μ₂ μ₃ 0 := by
    unfold hstar3; linarith
  have h_b : hstar3 μ₀ μ₁ μ₂ μ₃ b < 0 := by
    unfold hstar3
    have hA : 1 + 4 * b + b ^ 2 = 0 := by dsimp [b]; nlinarith
    have h1b : 4 * b + 2 * b ^ 2 < 0 := by dsimp [b]; nlinarith
    have h2b : 2 * b + 4 * b ^ 2 < 0 := by dsimp [b]; nlinarith
    have h3b : b + 4 * b ^ 2 + b ^ 3 = b * (1 + 4 * b + b ^ 2) := by ring
    rw [h3b, hA]; nlinarith
  have h_a : 0 < hstar3 μ₀ μ₁ μ₂ μ₃ a := by
    unfold hstar3
    have hA : 1 + 4 * a + a ^ 2 = 0 := by dsimp [a]; nlinarith
    have h1a : 0 < 4 * a + 2 * a ^ 2 := by dsimp [a]; nlinarith
    have h2a : 0 < 2 * a + 4 * a ^ 2 := by dsimp [a]; nlinarith
    have h3a : a + 4 * a ^ 2 + a ^ 3 = a * (1 + 4 * a + a ^ 2) := by ring
    rw [h3a, hA]; nlinarith
  set K := (4 * (μ₀ + μ₁ + μ₂ + μ₃) + 10) / μ₃
  have hK_pos : 0 < K := by positivity
  set M := -K - 10
  have hM_lt_a : M < a := by dsimp [M, a]; linarith
  have h_M : hstar3 μ₀ μ₁ μ₂ μ₃ M < 0 := by
    unfold hstar3
    have hM_neg : M ≤ -10 := by dsimp [M]; linarith
    have hM_mul : μ₃ * (-M) = 4 * (μ₀ + μ₁ + μ₂ + μ₃) + 10 + 10 * μ₃ := by
      dsimp [M, K]; field_simp; ring
    have hM2_pos : 0 < M ^ 2 := by nlinarith
    have h_quad : μ₃ * M + (μ₀ + 2 * μ₁ + 4 * μ₂ + 4 * μ₃) < 0 := by linarith
    have h_lin : (4 * μ₀ + 4 * μ₁ + 2 * μ₂ + μ₃) * M + μ₀ < 0 := by nlinarith
    have h_expand :
        μ₀ * (1 + 4 * M + M ^ 2) + μ₁ * (4 * M + 2 * M ^ 2) +
        μ₂ * (2 * M + 4 * M ^ 2) + μ₃ * (M + 4 * M ^ 2 + M ^ 3) =
        M ^ 2 * (μ₃ * M + (μ₀ + 2 * μ₁ + 4 * μ₂ + 4 * μ₃)) +
        ((4 * μ₀ + 4 * μ₁ + 2 * μ₂ + μ₃) * M + μ₀) := by ring
    rw [h_expand]
    have : M ^ 2 * (μ₃ * M + (μ₀ + 2 * μ₁ + 4 * μ₂ + 4 * μ₃)) < 0 :=
      mul_neg_of_pos_of_neg hM2_pos h_quad
    linarith
  have ⟨r₁, hr₁_mem, hr₁_zero⟩ := intermediate_value_Icc (le_of_lt hM_lt_a) hcont.continuousOn ⟨le_of_lt h_M, le_of_lt h_a⟩
  have ⟨r₂, hr₂_mem, hr₂_zero⟩ := intermediate_value_Icc' (le_of_lt hab) hcont.continuousOn ⟨le_of_lt h_b, le_of_lt h_a⟩
  have ⟨r₃, hr₃_mem, hr₃_zero⟩ := intermediate_value_Icc (le_of_lt hb0) hcont.continuousOn ⟨le_of_lt h_b, le_of_lt h_zero⟩
  refine ⟨r₁, r₂, r₃, ?_, ?_, ?_, hr₁_zero, hr₂_zero, hr₃_zero⟩
  · have hr₁_lt : r₁ < a := lt_of_le_of_ne hr₁_mem.2 (fun h => by rw [h] at hr₁_zero; linarith)
    have hr₂_gt : a < r₂ := lt_of_le_of_ne hr₂_mem.1 (fun h => by rw [← h] at hr₂_zero; linarith)
    linarith
  · have hr₂_lt : r₂ < b := lt_of_le_of_ne hr₂_mem.2 (fun h => by rw [h] at hr₂_zero; linarith)
    have hr₃_gt : b < r₃ := lt_of_le_of_ne hr₃_mem.1 (fun h => by rw [← h] at hr₃_zero; linarith)
    linarith
  · exact lt_of_le_of_ne hr₃_mem.2 (fun h => by rw [h] at hr₃_zero; linarith)

/-- Main Theorem for `n = 3`: For EVERY positive integer vector `(b₁, b₂, b₃) ∈ ℕ_{>0}^3`,
`X_3(b₁, b₂, b₃)` is magic positive (`μ₀, μ₁, μ₂ > 0`, `μ₃ ≥ 0`), and its `h*`-polynomial has
`deg(h*)` strictly distinct negative real roots (2 when `b = (1, 1, 1)`, 3 otherwise). -/
theorem b_parking_n3_magic_and_real_rooted (b₁ b₂ b₃ : ℕ)
    (_hb₁ : 1 ≤ b₁) (_hb₂ : 1 ≤ b₂) (_hb₃ : 1 ≤ b₃) :
    let c₁ : ℚ := ((b₁ - 1 : ℕ) : ℚ)
    let c₂ : ℚ := ((b₂ - 1 : ℕ) : ℚ)
    let c₃ : ℚ := ((b₃ - 1 : ℕ) : ℚ)
    (0 < mu3_0 c₁ c₂ c₃ ∧ 0 < mu3_1 c₁ c₂ c₃ ∧ 0 < mu3_2 c₁ c₂ c₃ ∧ 0 ≤ mu3_3 c₁ c₂ c₃) ∧
    (if b₁ = 1 ∧ b₂ = 1 ∧ b₃ = 1 then
      mu3_3 c₁ c₂ c₃ = 0 ∧
      ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧
        hstar3 (mu3_0 c₁ c₂ c₃ : ℝ) (mu3_1 c₁ c₂ c₃ : ℝ) (mu3_2 c₁ c₂ c₃ : ℝ) 0 r₁ = 0 ∧
        hstar3 (mu3_0 c₁ c₂ c₃ : ℝ) (mu3_1 c₁ c₂ c₃ : ℝ) (mu3_2 c₁ c₂ c₃ : ℝ) 0 r₂ = 0
    else
      0 < mu3_3 c₁ c₂ c₃ ∧
      ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < 0 ∧
        hstar3 (mu3_0 c₁ c₂ c₃ : ℝ) (mu3_1 c₁ c₂ c₃ : ℝ) (mu3_2 c₁ c₂ c₃ : ℝ) (mu3_3 c₁ c₂ c₃ : ℝ) r₁ = 0 ∧
        hstar3 (mu3_0 c₁ c₂ c₃ : ℝ) (mu3_1 c₁ c₂ c₃ : ℝ) (mu3_2 c₁ c₂ c₃ : ℝ) (mu3_3 c₁ c₂ c₃ : ℝ) r₂ = 0 ∧
        hstar3 (mu3_0 c₁ c₂ c₃ : ℝ) (mu3_1 c₁ c₂ c₃ : ℝ) (mu3_2 c₁ c₂ c₃ : ℝ) (mu3_3 c₁ c₂ c₃ : ℝ) r₃ = 0) := by
  intro c₁ c₂ c₃
  have hm := magic_pos_n3 c₁ c₂ c₃ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hm, ?_⟩
  split_ifs with h111
  · rcases h111 with ⟨rfl, rfl, rfl⟩
    refine ⟨by unfold mu3_3; dsimp [c₁, c₂, c₃]; norm_num, ?_⟩
    exact hstar3_two_distinct_neg_roots_of_mu3_zero _ _ _
      (Rat.cast_pos.mpr hm.1) (Rat.cast_pos.mpr hm.2.1) (Rat.cast_pos.mpr hm.2.2.1)
  · have hne : 0 < c₁ ∨ 0 < c₂ ∨ 0 < c₃ := by
      by_contra h
      push Not at h
      apply h111
      have h1 : b₁ - 1 = 0 := Nat.cast_eq_zero.mp (le_antisymm h.1 (Nat.cast_nonneg _))
      have h2 : b₂ - 1 = 0 := Nat.cast_eq_zero.mp (le_antisymm h.2.1 (Nat.cast_nonneg _))
      have h3 : b₃ - 1 = 0 := Nat.cast_eq_zero.mp (le_antisymm h.2.2 (Nat.cast_nonneg _))
      omega
    have h3pos := mu3_3_pos_of_ne_zero c₁ c₂ c₃ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hne
    refine ⟨h3pos, ?_⟩
    exact hstar3_three_distinct_neg_roots _ _ _ _
      (Rat.cast_pos.mpr hm.1) (Rat.cast_pos.mpr hm.2.1)
      (Rat.cast_pos.mpr hm.2.2.1) (Rat.cast_pos.mpr h3pos)

def hstar4 (μ₀ μ₁ μ₂ μ₃ μ₄ z : ℝ) : ℝ :=
  μ₀ * ((z + 1) * (z ^ 2 + 10 * z + 1)) +
  μ₁ * (2 * z * (z ^ 2 + 7 * z + 4)) +
  μ₂ * (4 * z * (z ^ 2 + 4 * z + 1)) +
  μ₃ * (2 * z * (4 * z ^ 2 + 7 * z + 1)) +
  μ₄ * (z * (z + 1) * (z ^ 2 + 10 * z + 1))

theorem hstar4_ehrhart_coeffs (μ₀ μ₁ μ₂ μ₃ μ₄ : ℝ) :
    let E : ℝ → ℝ := fun t =>
      μ₀ * (t + 1)^4 + μ₁ * t * (t + 1)^3 + μ₂ * t^2 * (t + 1)^2 + μ₃ * t^3 * (t + 1) + μ₄ * t^4
    (E 0) = μ₀ ∧
    (E 1 - 5 * E 0) = 11 * μ₀ + 8 * μ₁ + 4 * μ₂ + 2 * μ₃ + μ₄ ∧
    (E 2 - 5 * E 1 + 10 * E 0) = 11 * μ₀ + 14 * μ₁ + 16 * μ₂ + 14 * μ₃ + 11 * μ₄ ∧
    (E 3 - 5 * E 2 + 10 * E 1 - 10 * E 0) = μ₀ + 2 * μ₁ + 4 * μ₂ + 8 * μ₃ + 11 * μ₄ ∧
    (E 4 - 5 * E 3 + 10 * E 2 - 10 * E 1 + 5 * E 0) = μ₄ := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

set_option maxHeartbeats 400000 in
theorem hstar4_four_distinct_neg_roots (μ₀ μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h₀ : 0 < μ₀) (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) (h₃ : 0 < μ₃) (h₄ : 0 < μ₄) :
    ∃ r₁ r₂ r₃ r₄ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < 0 ∧
      hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ r₁ = 0 ∧
      hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ r₂ = 0 ∧
      hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ r₃ = 0 ∧
      hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ r₄ = 0 := by
  have hcont : Continuous (hstar4 μ₀ μ₁ μ₂ μ₃ μ₄) := by
    unfold hstar4; fun_prop
  set s := Real.sqrt 6
  have hs2 : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : (2 : ℝ) < s := by nlinarith
  have hs_lt : s < (5 : ℝ) / 2 := by nlinarith
  set a := -5 - 2 * s
  set b := (-1 : ℝ)
  set c := -5 + 2 * s
  have hab : a < b := by linarith
  have hbc : b < c := by linarith
  have hc0 : c < 0 := by linarith
  have h_zero : 0 < hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ 0 := by
    unfold hstar4; linarith
  have h_c : hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ c < 0 := by
    unfold hstar4
    have hA : c ^ 2 + 10 * c + 1 = 0 := by dsimp [c]; nlinarith
    have h1c : 2 * c * (c ^ 2 + 7 * c + 4) < 0 := by
      have : c ^ 2 + 7 * c + 4 = -3 * c + 3 := by linarith
      rw [this]; nlinarith
    have h2c : 4 * c * (c ^ 2 + 4 * c + 1) < 0 := by
      have : c ^ 2 + 4 * c + 1 = -6 * c := by linarith
      rw [this]; nlinarith
    have h3c : 2 * c * (4 * c ^ 2 + 7 * c + 1) < 0 := by
      have : 4 * c ^ 2 + 7 * c + 1 = -33 * c - 3 := by linarith
      rw [this]; dsimp [c]; nlinarith
    rw [hA]; nlinarith
  have h_b : 0 < hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ b := by
    unfold hstar4; dsimp [b]; nlinarith
  have h_a : hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ a < 0 := by
    unfold hstar4
    have hA : a ^ 2 + 10 * a + 1 = 0 := by dsimp [a]; nlinarith
    have h1a : 2 * a * (a ^ 2 + 7 * a + 4) < 0 := by
      have : a ^ 2 + 7 * a + 4 = -3 * a + 3 := by linarith
      rw [this]; nlinarith
    have h2a : 4 * a * (a ^ 2 + 4 * a + 1) < 0 := by
      have : a ^ 2 + 4 * a + 1 = -6 * a := by linarith
      rw [this]; nlinarith
    have h3a : 2 * a * (4 * a ^ 2 + 7 * a + 1) < 0 := by
      have : 4 * a ^ 2 + 7 * a + 1 = -33 * a - 3 := by linarith
      rw [this]; dsimp [a]; nlinarith
    rw [hA]; nlinarith
  set K := (20 * (μ₀ + μ₁ + μ₂ + μ₃ + μ₄) + 1) / μ₄
  have hK_pos : 0 < K := by positivity
  set M := -K - 20
  have hM_lt_a : M < a := by dsimp [M, a]; linarith
  have h_M : 0 < hstar4 μ₀ μ₁ μ₂ μ₃ μ₄ M := by
    unfold hstar4
    have hM_neg : M ≤ -20 := by dsimp [M]; linarith
    have hM_mul : μ₄ * (-M) = 20 * (μ₀ + μ₁ + μ₂ + μ₃ + μ₄) + 1 + 20 * μ₄ := by
      dsimp [M, K]; field_simp; ring
    have h_top : 0 < μ₄ * M ^ 4 + (μ₀ + 2 * μ₁ + 4 * μ₂ + 8 * μ₃ + 11 * μ₄) * M ^ 3 := by
      have : μ₄ * M ^ 4 + (μ₀ + 2 * μ₁ + 4 * μ₂ + 8 * μ₃ + 11 * μ₄) * M ^ 3 =
          (-M) ^ 3 * (μ₄ * (-M) - (μ₀ + 2 * μ₁ + 4 * μ₂ + 8 * μ₃ + 11 * μ₄)) := by ring
      rw [this]
      have hpos1 : 0 < (-M) ^ 3 := pow_pos (by linarith) 3
      have hpos2 : 0 < μ₄ * (-M) - (μ₀ + 2 * μ₁ + 4 * μ₂ + 8 * μ₃ + 11 * μ₄) := by linarith
      exact mul_pos hpos1 hpos2
    have h_mid : 0 < (11 * μ₀ + 14 * μ₁ + 16 * μ₂ + 14 * μ₃ + 11 * μ₄) * M ^ 2 +
        (11 * μ₀ + 8 * μ₁ + 4 * μ₂ + 2 * μ₃ + μ₄) * M + μ₀ := by
      have h1 : (11 * μ₀ + 14 * μ₁ + 16 * μ₂ + 14 * μ₃ + 11 * μ₄) * (-M) >
          (11 * μ₀ + 8 * μ₁ + 4 * μ₂ + 2 * μ₃ + μ₄) := by nlinarith
      nlinarith
    have h_expand :
        μ₀ * ((M + 1) * (M ^ 2 + 10 * M + 1)) +
        μ₁ * (2 * M * (M ^ 2 + 7 * M + 4)) +
        μ₂ * (4 * M * (M ^ 2 + 4 * M + 1)) +
        μ₃ * (2 * M * (4 * M ^ 2 + 7 * M + 1)) +
        μ₄ * (M * (M + 1) * (M ^ 2 + 10 * M + 1)) =
        (μ₄ * M ^ 4 + (μ₀ + 2 * μ₁ + 4 * μ₂ + 8 * μ₃ + 11 * μ₄) * M ^ 3) +
        ((11 * μ₀ + 14 * μ₁ + 16 * μ₂ + 14 * μ₃ + 11 * μ₄) * M ^ 2 +
         (11 * μ₀ + 8 * μ₁ + 4 * μ₂ + 2 * μ₃ + μ₄) * M + μ₀) := by ring
    linarith
  have ⟨r₁, hr₁_mem, hr₁_zero⟩ := intermediate_value_Icc' (le_of_lt hM_lt_a) hcont.continuousOn ⟨le_of_lt h_a, le_of_lt h_M⟩
  have ⟨r₂, hr₂_mem, hr₂_zero⟩ := intermediate_value_Icc (le_of_lt hab) hcont.continuousOn ⟨le_of_lt h_a, le_of_lt h_b⟩
  have ⟨r₃, hr₃_mem, hr₃_zero⟩ := intermediate_value_Icc' (le_of_lt hbc) hcont.continuousOn ⟨le_of_lt h_c, le_of_lt h_b⟩
  have ⟨r₄, hr₄_mem, hr₄_zero⟩ := intermediate_value_Icc (le_of_lt hc0) hcont.continuousOn ⟨le_of_lt h_c, le_of_lt h_zero⟩
  refine ⟨r₁, r₂, r₃, r₄, ?_, ?_, ?_, ?_, hr₁_zero, hr₂_zero, hr₃_zero, hr₄_zero⟩
  · have h1 := lt_of_le_of_ne hr₁_mem.2 (fun h => by rw [h] at hr₁_zero; exact (ne_of_lt h_a) hr₁_zero)
    have h2 := lt_of_le_of_ne hr₂_mem.1 (fun h => by rw [← h] at hr₂_zero; exact (ne_of_lt h_a) hr₂_zero)
    exact lt_trans h1 h2
  · have h2 := lt_of_le_of_ne hr₂_mem.2 (fun h => by rw [h] at hr₂_zero; exact (ne_of_gt h_b) hr₂_zero)
    have h3 := lt_of_le_of_ne hr₃_mem.1 (fun h => by rw [← h] at hr₃_zero; exact (ne_of_gt h_b) hr₃_zero)
    exact lt_trans h2 h3
  · have h3 := lt_of_le_of_ne hr₃_mem.2 (fun h => by rw [h] at hr₃_zero; exact (ne_of_lt h_c) hr₃_zero)
    have h4 := lt_of_le_of_ne hr₄_mem.1 (fun h => by rw [← h] at hr₄_zero; exact (ne_of_lt h_c) hr₄_zero)
    exact lt_trans h3 h4
  · exact lt_of_le_of_ne hr₄_mem.2 (fun h => by rw [h] at hr₄_zero; exact (ne_of_gt h_zero) hr₄_zero)

/-- Main Theorem for `n = 4`: For EVERY positive integer vector `(b₁, b₂, b₃, b₄) ∈ ℕ_{>0}^4`,
`X_4(b₁, b₂, b₃, b₄)` is strictly magic positive and its `h*`-polynomial has 4 strictly distinct
negative real roots. -/
theorem b_parking_n4_magic_and_real_rooted (b₁ b₂ b₃ b₄ : ℕ)
    (_hb₁ : 1 ≤ b₁) (_hb₂ : 1 ≤ b₂) (_hb₃ : 1 ≤ b₃) (_hb₄ : 1 ≤ b₄) :
    let c₁ : ℚ := ((b₁ - 1 : ℕ) : ℚ)
    let c₂ : ℚ := ((b₂ - 1 : ℕ) : ℚ)
    let c₃ : ℚ := ((b₃ - 1 : ℕ) : ℚ)
    let c₄ : ℚ := ((b₄ - 1 : ℕ) : ℚ)
    (0 < mu4_0 c₁ c₂ c₃ c₄ ∧ 0 < mu4_1 c₁ c₂ c₃ c₄ ∧ 0 < mu4_2 c₁ c₂ c₃ c₄ ∧
     0 < mu4_3 c₁ c₂ c₃ c₄ ∧ 0 < mu4_4 c₁ c₂ c₃ c₄) ∧
    (∃ r₁ r₂ r₃ r₄ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < 0 ∧
      hstar4 (mu4_0 c₁ c₂ c₃ c₄ : ℝ) (mu4_1 c₁ c₂ c₃ c₄ : ℝ) (mu4_2 c₁ c₂ c₃ c₄ : ℝ)
        (mu4_3 c₁ c₂ c₃ c₄ : ℝ) (mu4_4 c₁ c₂ c₃ c₄ : ℝ) r₁ = 0 ∧
      hstar4 (mu4_0 c₁ c₂ c₃ c₄ : ℝ) (mu4_1 c₁ c₂ c₃ c₄ : ℝ) (mu4_2 c₁ c₂ c₃ c₄ : ℝ)
        (mu4_3 c₁ c₂ c₃ c₄ : ℝ) (mu4_4 c₁ c₂ c₃ c₄ : ℝ) r₂ = 0 ∧
      hstar4 (mu4_0 c₁ c₂ c₃ c₄ : ℝ) (mu4_1 c₁ c₂ c₃ c₄ : ℝ) (mu4_2 c₁ c₂ c₃ c₄ : ℝ)
        (mu4_3 c₁ c₂ c₃ c₄ : ℝ) (mu4_4 c₁ c₂ c₃ c₄ : ℝ) r₃ = 0 ∧
      hstar4 (mu4_0 c₁ c₂ c₃ c₄ : ℝ) (mu4_1 c₁ c₂ c₃ c₄ : ℝ) (mu4_2 c₁ c₂ c₃ c₄ : ℝ)
        (mu4_3 c₁ c₂ c₃ c₄ : ℝ) (mu4_4 c₁ c₂ c₃ c₄ : ℝ) r₄ = 0) := by
  intro c₁ c₂ c₃ c₄
  have hm := magic_pos_n4 c₁ c₂ c₃ c₄
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hm, ?_⟩
  exact hstar4_four_distinct_neg_roots
    (mu4_0 c₁ c₂ c₃ c₄ : ℝ) (mu4_1 c₁ c₂ c₃ c₄ : ℝ) (mu4_2 c₁ c₂ c₃ c₄ : ℝ)
    (mu4_3 c₁ c₂ c₃ c₄ : ℝ) (mu4_4 c₁ c₂ c₃ c₄ : ℝ)
    ((Rat.cast_pos (K := ℝ)).mpr hm.1) ((Rat.cast_pos (K := ℝ)).mpr hm.2.1)
    ((Rat.cast_pos (K := ℝ)).mpr hm.2.2.1) ((Rat.cast_pos (K := ℝ)).mpr hm.2.2.2.1)
    ((Rat.cast_pos (K := ℝ)).mpr hm.2.2.2.2)

end BParkingMagic
