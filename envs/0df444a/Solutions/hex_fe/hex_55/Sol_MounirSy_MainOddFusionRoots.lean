-- Prove2me | solution 1 for MounirSy.MainOddFusionRoots
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:19.377435+00:00
-- url     : https://prove2.me/submissions/f491f50e-ed64-4b89-af0f-2ecf24857014

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/007-odd-fusion/OddFusion.lean
import Definitions.hex_3e.hex_b2.Def_MounirSy_OddFusionRoots
/-!
# Zeros of the antidiagonal polynomials of the odd-number self-fusion matrix
Mounir Sy. OEIS A202674, conjecture of Peter Bala.

Both matrix indices start at 0. The row polynomial is defined directly by
evaluating the finite sum at an arbitrary complex number.
-/

namespace OddFusion
open Finset Complex
open scoped ComplexConjugate





def row (n : ℕ) (x : ℂ) := ∑ k ∈ range (n+1), entry k (n-k) * x^k

def layer (n : ℕ) (x : ℂ) :=
  ∑ k ∈ range (n+1), oddTerm k * oddTerm (n-k) * x^k

theorem first (b : ℕ) : entry 0 b = oddTerm 0 * oddTerm b := by simp [entry]

theorem last (a : ℕ) : entry a 0 = oddTerm a * oddTerm 0 := by simp [entry]

theorem inside (a b : ℕ) :
    entry (a+1) (b+1) = oddTerm (a+1) * oddTerm (b+1) + entry a b := by
  unfold entry
  rw [show min (a+1) (b+1) = min a b+1 by omega, sum_range_succ']
  simp [add_comm]

theorem layers (n : ℕ) (x : ℂ) : row (n+2) x = layer (n+2) x + x*row n x := by
  unfold row layer
  rw [sum_range_succ, sum_range_succ' _ (n+1), sum_range_succ _ (n+2),
      sum_range_succ' _ (n+1), first, Nat.sub_self, last, mul_sum]
  have h : (∑ k ∈ range (n+1), entry (k+1) (n+2-(k+1)) * x^(k+1)) =
      (∑ k ∈ range (n+1), oddTerm (k+1) * oddTerm (n+2-(k+1)) * x^(k+1)) +
      ∑ k ∈ range (n+1), x * (entry k (n-k) * x^k) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show n+2-(k+1)=n-k+1 by omega, inside, pow_succ]
    ring
  rw [h]
  ring

def S (n : ℕ) (x : ℂ) := ∑ k ∈ range (n+1), x^k
def D (n : ℕ) (x : ℂ) := ∑ k ∈ range (n+1), (2*(k:ℂ)-n) * x^k
def E (n : ℕ) (x : ℂ) := ((n:ℂ)+1)*(x^(n+1)+1) - (x+1)*S n x

theorem geom (n : ℕ) (x : ℂ) : S n x * (x-1) = x^(n+1)-1 :=
  geom_sum_mul x _

theorem weighted_geom (n : ℕ) (x : ℂ) : (x-1)*D n x = E n x := by
  unfold E
  rw [eq_sub_iff_add_eq]
  let F (k : ℕ) := (2*(k:ℂ)-n-1)*x^k
  unfold D S
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ k ∈ range (n+1), (F (k+1) - F k) := by
      apply sum_congr rfl
      intro k _
      unfold F
      push_cast
      rw [pow_succ]
      ring
    _ = _ := by rw [sum_range_sub]; unfold F; push_cast; ring

theorem odd_layer (n : ℕ) (x : ℂ) :
    (x-1)*layer n x = (x-1)*S n x + 2*(x+1)*D n x := by
  let F (k : ℕ) := 4*(k:ℂ)*(n-k+1)*x^k
  rw [← sub_eq_zero]
  unfold layer S D
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  calc
    _ = ∑ k ∈ range (n+1), (F (k+1) - F k) := by
      apply sum_congr rfl
      intro k hk
      have h : k ≤ n := by have := mem_range.mp hk; omega
      unfold F oddTerm
      rw [Nat.cast_sub h, pow_succ]
      push_cast
      ring
    _ = 0 := by rw [sum_range_sub]; unfold F; push_cast; ring

theorem layer_eq (n : ℕ) (x : ℂ) :
    (x-1)^2*layer n x = (x-1)^2*S n x + 2*(x+1)*E n x := by
  rw [← weighted_geom]
  linear_combination (x-1) * odd_layer n x


def Y (m : ℕ) (x : ℂ) := x^(m+1)-1
def V (m : ℕ) (x : ℂ) := ((m:ℂ)+1)*(x^(m+1)+1)*(x-1) - (x+1)*Y m x

theorem Y_eq (n : ℕ) (x : ℂ) : Y n x = S n x * (x-1) := (geom n x).symm

theorem V_eq (n : ℕ) (x : ℂ) : V n x = E n x * (x-1) := by
  rw [V, Y_eq, E]
  ring

def pair (p q : ℕ) (x : ℂ) :=
  (x-1)^2*S p x*S q x + 2*(x+1)*(E p x*S q x + S p x*E q x)

def cleared (p q : ℕ) (x : ℂ) :=
  (x-1)^2*Y p x*Y q x + 2*(x+1)*(V p x*Y q x + Y p x*V q x)

theorem cleared_eq (p q : ℕ) (x : ℂ) : cleared p q x = pair p q x * (x-1)^2 := by
  simp only [cleared, pair, V_eq, Y_eq]
  ring

set_option maxHeartbeats 1500000 in
theorem cleared_step (p q : ℕ) (x : ℂ) :
    cleared (p+1) (q+1) x = x * cleared p q x +
    ((x-1)^2*Y (p+q+2) x + 2*(x+1)*V (p+q+2) x)*(x-1) := by
  unfold cleared V Y
  push_cast
  simp only [pow_add, pow_one]
  ring

theorem pair_step (p q : ℕ) (x : ℂ) (hx : x ≠ 1) :
    pair (p+1) (q+1) x = x * pair p q x + (x-1)^2 * layer (p+q+2) x := by
  have h := cleared_step p q x
  rw [cleared_eq, cleared_eq, Y_eq, V_eq] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hx))
  rw [h, layer_eq]
  ring

theorem identity_step (p q : ℕ) (x : ℂ) (hx : x ≠ 1)
    (ih : (x-1)^2 * row (p+q) x = pair p q x) :
    (x-1)^2 * row (p+1+(q+1)) x = pair (p+1) (q+1) x := by
  rw [pair_step _ _ _ hx, ← ih, show p+1+(q+1) = p+q+2 by omega, layers]
  ring

theorem even_odd (p : ℕ) (x : ℂ) (hx : x ≠ 1) :
    (x-1)^2 * row (p+p) x = pair p p x ∧
    (x-1)^2 * row (p+(p+1)) x = pair p (p+1) x := by
  induction p with
  | zero =>
    constructor <;> norm_num [pair, S, E, row, entry, oddTerm, sum_range_succ]
    ring
  | succ p ih =>
    exact ⟨identity_step p p x hx ih.1, identity_step p (p+1) x hx ih.2⟩

theorem factorization (n : ℕ) (x : ℂ) (hx : x ≠ 1) :
    (x-1)^2 * row n x = pair (n/2) ((n+1)/2) x := by
  obtain ⟨he,ho⟩ := even_odd (n/2) x hx
  by_cases h : n = n/2 + n/2
  · rw [show (n+1)/2=n/2 by omega]
    rwa [← h] at he
  · rw [show (n+1)/2=n/2+1 by omega]
    rwa [show n/2+(n/2+1)=n by omega] at ho


def gap (m : ℕ) (x : ℂ) :=
  ((m:ℝ)+1)*(∑ j ∈ range (m+1), normSq x ^ j) - normSq (S m x)

theorem real_bound (m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (m+1), f j)^2 ≤ ((m:ℝ)+1)*(∑ j ∈ range (m+1), f j^2) := by
  simpa using sum_mul_sq_le_sq_mul_sq (range (m+1)) (fun _ => (1:ℝ)) f

theorem gap_nonneg (m : ℕ) (x : ℂ) : 0 ≤ gap m x := by
  have h := add_le_add (real_bound m (fun j => (x^j).re)) (real_bound m (fun j => (x^j).im))
  have he : (∑ j ∈ range (m+1), normSq x ^ j) =
      (∑ j ∈ range (m+1), (x^j).re ^ 2) + ∑ j ∈ range (m+1), (x^j).im ^ 2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← map_pow, normSq_apply, sq, sq]
  rw [gap, he, normSq_apply, S, re_sum, im_sum]
  linarith only [h]

theorem sum_ne (m : ℕ) (x : ℂ) (hx : normSq x ≠ 1) : S m x ≠ 0 := by
  intro h
  have he := geom m x
  rw [h, zero_mul] at he
  have hp := sub_eq_zero.mp he.symm
  apply hx
  apply (pow_left_inj₀ (normSq_nonneg x) (by norm_num : (0:ℝ) ≤ 1)
    (show m+1 ≠ 0 by omega)).mp
  rw [← map_pow, hp, map_one, one_pow]

theorem radial (x : ℂ) : ((x-1) * conj (x+1)).re = normSq x - 1 := by
  simp [mul_re, normSq_apply]
  ring

theorem radial_rev (x : ℂ) : ((x+1) * conj (x-1)).re = normSq x - 1 := by
  simp [mul_re, normSq_apply]
  ring

theorem re_scale (a : ℝ) (w : ℂ) : ((a:ℂ)*w).re = a*w.re := by
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

theorem projection (m : ℕ) (x : ℂ) :
    (E m x * conj (S m x * (x-1))).re = (normSq x - 1) * gap m x := by
  have hid : E m x * conj (S m x * (x-1)) =
      ((m:ℂ)+1)*((x^(m+1)+1)*conj (x^(m+1)-1)) -
      (normSq (S m x) : ℂ)*((x+1)*conj (x-1)) := by
    rw [E, ← geom, ← mul_conj, map_mul]
    ring
  have hr := geom_sum_mul (normSq x) (m+1)
  rw [hid, sub_re, mul_re, re_scale, radial_rev, radial_rev, map_pow, gap]
  simp only [zero_mul, sub_zero, add_re, add_im, natCast_re,
             natCast_im, one_re, one_im, zero_add]
  linear_combination -((m:ℝ)+1)*hr


/-- The real factor in the projection identity. -/
def weight (p q : ℕ) (x : ℂ) : ℝ :=
  normSq (x-1)*normSq (S p x)*normSq (S q x) +
  2*normSq (x+1)*(normSq (S q x)*gap p x + normSq (S p x)*gap q x)

theorem weight_pos (p q : ℕ) (x : ℂ) (hx : normSq x ≠ 1) : 0 < weight p q x := by
  have h : x ≠ 1 := by
    intro h
    exact hx (by rw [h, map_one])
  have h₁ := normSq_pos.mpr (sub_ne_zero.mpr h)
  have hp := normSq_pos.mpr (sum_ne p x hx)
  have hq := normSq_pos.mpr (sum_ne q x hx)
  have hg := gap_nonneg p x
  have hg' := gap_nonneg q x
  have h₂ := normSq_nonneg (x+1)
  unfold weight
  positivity

theorem product_projection (p q : ℕ) (x : ℂ) :
    (pair p q x * conj ((x-1)*(x+1)*S p x*S q x)).re =
      (normSq x-1)*weight p q x := by
  have hid : pair p q x * conj ((x-1)*(x+1)*S p x*S q x) =
      ((normSq (x-1)*normSq (S p x)*normSq (S q x) : ℝ) : ℂ)*((x-1)*conj (x+1)) +
      ((2*normSq (x+1):ℝ) : ℂ) * (
        (normSq (S q x):ℂ)*(E p x * conj (S p x * (x-1))) +
        (normSq (S p x):ℂ)*(E q x * conj (S q x * (x-1)))) := by
    unfold pair
    push_cast
    simp only [map_mul, ← mul_conj]
    ring
  rw [hid]
  simp only [add_re, re_scale, radial, projection, weight]
  ring

theorem pair_ne (p q : ℕ) (x : ℂ) (hx : normSq x ≠ 1) : pair p q x ≠ 0 := by
  intro he
  have h := product_projection p q x
  rw [he, zero_mul, zero_re] at h
  exact mul_ne_zero (sub_ne_zero.mpr hx) (weight_pos p q x hx).ne' h.symm

/-- Bala's conjecture. Every zero of every row has complex modulus one. -/
theorem main (n : ℕ) (x : ℂ) (h : row n x = 0) : ‖x‖ = 1 := by
  have he : normSq x = 1 := by
    by_contra hx
    have hx' : x ≠ 1 := by
      intro eq
      exact hx (by rw [eq, map_one])
    apply pair_ne (n/2) ((n+1)/2) x hx
    rw [← factorization n x hx', h, mul_zero]
  apply (pow_left_inj₀ (norm_nonneg x) (by norm_num : (0:ℝ) ≤ 1)
    (show 2 ≠ (0:ℕ) by decide)).mp
  rw [Complex.sq_norm, he, one_pow]



theorem eval_row (n : ℕ) (x : ℂ) :
    (rowPolynomial n).eval x = row n x := by
  simp [rowPolynomial, Polynomial.eval_finsetSum, row]

/-- Polynomial-root formulation of the conjecture, with no restrictions on n. -/
theorem roots_on_circle (n : ℕ) (x : ℂ) (h : (rowPolynomial n).IsRoot x) :
    ‖x‖ = 1 := by
  apply main n x
  rw [← eval_row]
  exact h

/- Axiom audit of all explicit named declarations. -/

end OddFusion

open OddFusion

theorem solution (n : ℕ) (x : ℂ) (h : (rowPolynomial n).IsRoot x) :
    ‖x‖ = 1 := OddFusion.roots_on_circle n x h
