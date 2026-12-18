-- Prove2me | solution 1 for ShortPathDequant.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:47:42.754722+00:00
-- url     : https://prove2.me/submissions/ad852a47-5939-4a87-a9e7-34ef528b1207

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant

/-- The point mass of the product distribution is a product over the coordinates. -/
private lemma flipWeight_eq_prod {n : ℕ} (q : ℝ) (t : Cube n) :
    flipWeight q t = ∏ i, (if t i = true then q else 1 - q) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  unfold flipWeight wt
  congr 2
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => t i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Sums of coordinatewise products over the cube factorise. -/
private lemma sum_prod_eq {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ t : Cube n, ∏ i, g i (t i) = ∏ i, ∑ b : Bool, g i b :=
  (Fintype.prod_sum g).symm

/-- The probability of an event depending on the single coordinate `i`. -/
private lemma flipProb_coord {n : ℕ} (q : ℝ) (i : Fin n) (E : Bool → Prop) [DecidablePred E] :
    flipProb q (univ.filter fun t : Cube n => E (t i))
      = ∑ b : Bool, (if E b then (1 : ℝ) else 0) * (if b = true then q else 1 - q) := by
  unfold flipProb
  rw [Finset.sum_filter]
  have h : ∀ t : Cube n, (if E (t i) then flipWeight q t else 0)
      = ∏ j, ((if j = i then (if E (t j) then (1 : ℝ) else 0) else 1) *
          (if t j = true then q else 1 - q)) := by
    intro t
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i, if_pos (mem_univ i),
      ← flipWeight_eq_prod]
    split_ifs <;> simp
  simp_rw [h]
  rw [sum_prod_eq (fun j b => (if j = i then (if E b then (1 : ℝ) else 0) else 1) *
    (if b = true then q else 1 - q))]
  have h2 : ∀ j : Fin n, ∑ b : Bool, (if j = i then (if E b then (1 : ℝ) else 0) else 1) *
      (if b = true then q else 1 - q)
      = if j = i then ∑ b : Bool, (if E b then (1 : ℝ) else 0) * (if b = true then q else 1 - q)
        else 1 := by
    intro j
    split_ifs with hj
    · rfl
    · simp [Fintype.sum_bool]
  simp_rw [h2]
  rw [Finset.prod_ite_eq' univ i, if_pos (mem_univ i)]

/-- `sgn (a xor b) = sgn a * sgn b`. -/
private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-- The noisy expectation of one monomial. -/
private lemma sum_monomial {n : ℕ} (q : ℝ) (x : Cube n) (S : Finset (Fin n)) :
    ∑ t : Cube n, flipWeight q t * ∏ i ∈ S, sgn (odot x t i)
      = (1 - 2 * q) ^ S.card * ∏ i ∈ S, sgn (x i) := by
  have h : ∀ t : Cube n, flipWeight q t * ∏ i ∈ S, sgn (odot x t i)
      = ∏ j, ((if t j = true then q else 1 - q) *
          (if j ∈ S then sgn (xor (x j) (t j)) else 1)) := by
    intro t
    rw [Finset.prod_mul_distrib, ← flipWeight_eq_prod, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  simp_rw [h]
  rw [sum_prod_eq (fun j b => (if b = true then q else 1 - q) *
    (if j ∈ S then sgn (xor (x j) b) else 1))]
  have h2 : ∀ j : Fin n, ∑ b : Bool, (if b = true then q else 1 - q) *
      (if j ∈ S then sgn (xor (x j) b) else 1)
      = if j ∈ S then (1 - 2 * q) * sgn (x j) else 1 := by
    intro j
    split_ifs with hj
    · rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false, sgn_xor]
      simp only [sgn, if_true, Bool.false_eq_true, if_false]
      ring
    · simp [Fintype.sum_bool]
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const]

/-- **Proposition 3.1** (Correlated-pair contraction), arXiv:2604.12131v1, p. 13 (PDF 15).

`H` is a homogeneous degree-`k` objective (`k ≥ 1`, `H ≢ 0`, the standing assumptions of
Section 3.1) with optimum `x*`. Let `t` have independent coordinates with `Pr[t_i = −1] = q`
(`flipWeight q`), `ρ = 1 − 2q`, and `X = x* ⊙ t`. Then every coordinate satisfies
`Pr[X_i = x*_i] = 1 − q` and `Pr[X_i = −x*_i] = q`, and `E[H(X)] = ρ^k H_min`. -/
theorem solution {n k : ℕ} (hk : 1 ≤ k) (P : HomogPoly n k) (hP : ∃ x, P.eval x ≠ 0)
    (xstar : Cube n) (hxstar : P.eval xstar = Hmin P.eval) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    (∀ i : Fin n,
      flipProb q (univ.filter fun t => odot xstar t i = xstar i) = 1 - q ∧
      flipProb q (univ.filter fun t => odot xstar t i ≠ xstar i) = q) ∧
    ∑ t : Cube n, flipWeight q t * P.eval (odot xstar t) = (1 - 2 * q) ^ k * Hmin P.eval := by
  classical
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · have h := flipProb_coord (n := n) q i (fun b => xor (xstar i) b = xstar i)
    rw [Fintype.sum_bool] at h
    refine h.trans ?_
    cases xstar i <;> simp
  · have h := flipProb_coord (n := n) q i (fun b => xor (xstar i) b ≠ xstar i)
    rw [Fintype.sum_bool] at h
    refine h.trans ?_
    cases xstar i <;> simp
  · rw [← hxstar]
    unfold HomogPoly.eval
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h : ∀ S ∈ P.F, ∑ t : Cube n, flipWeight q t * (P.c S * ∏ i ∈ S, sgn (odot xstar t i))
        = (1 - 2 * q) ^ k * (P.c S * ∏ i ∈ S, sgn (xstar i)) := by
      intro S hS
      have h1 : ∀ t : Cube n, flipWeight q t * (P.c S * ∏ i ∈ S, sgn (odot xstar t i))
          = P.c S * (flipWeight q t * ∏ i ∈ S, sgn (odot xstar t i)) := fun t => by ring
      simp_rw [h1]
      rw [← Finset.mul_sum, sum_monomial, P.card_eq S hS]
      ring
    rw [Finset.sum_congr rfl h]
