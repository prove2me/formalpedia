-- Prove2me | solution 1 for ShortPathDequant.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:49:02.824534+00:00
-- url     : https://prove2.me/submissions/6d714066-d762-4529-b2a4-4b07588836bf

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

/-- The noisy expectation of a homogeneous objective. -/
private lemma expect_eval {n k : ℕ} (P : HomogPoly n k) (x : Cube n) (q : ℝ) :
    ∑ t : Cube n, flipWeight q t * P.eval (odot x t) = (1 - 2 * q) ^ k * P.eval x := by
  unfold HomogPoly.eval
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ S ∈ P.F, ∑ t : Cube n, flipWeight q t * (P.c S * ∏ i ∈ S, sgn (odot x t i))
      = (1 - 2 * q) ^ k * (P.c S * ∏ i ∈ S, sgn (x i)) := by
    intro S hS
    have h1 : ∀ t : Cube n, flipWeight q t * (P.c S * ∏ i ∈ S, sgn (odot x t i))
        = P.c S * (flipWeight q t * ∏ i ∈ S, sgn (odot x t i)) := fun t => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, sum_monomial, P.card_eq S hS]
    ring
  rw [Finset.sum_congr rfl h]

/-- The point masses are nonnegative. -/
private lemma flipWeight_nonneg {n : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : Cube n) :
    0 ≤ flipWeight q t := by
  unfold flipWeight
  exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)

/-- The point masses sum to one. -/
private lemma flipWeight_sum {n : ℕ} (q : ℝ) : ∑ t : Cube n, flipWeight q t = 1 := by
  simp_rw [flipWeight_eq_prod]
  rw [sum_prod_eq (fun _ b => if b = true then q else 1 - q)]
  simp [Fintype.sum_bool]

/-- **Proposition 3.2** (One-sided lower-tail bound), arXiv:2604.12131v1, p. 13 (PDF 15).

In the setting of Proposition 3.1 (`k ≥ 1`, `H ≢ 0`, optimum `x*`, flip probability `q ∈ [0, 1]`,
`ρ = 1 − 2q`, `X = x* ⊙ t`) and for `η ∈ (0, 1)`:
`Pr[H(X) ≤ (1 − η) H_min] ≥ 1 − (1 − ρ^k)/η`. -/
theorem solution {n k : ℕ} (hk : 1 ≤ k) (P : HomogPoly n k) (hP : ∃ x, P.eval x ≠ 0)
    (xstar : Cube n) (hxstar : P.eval xstar = Hmin P.eval) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - (1 - (1 - 2 * q) ^ k) / η
      ≤ flipProb q (univ.filter fun t => P.eval (odot xstar t) ≤ (1 - η) * Hmin P.eval) := by
  classical
  set m := Hmin P.eval with hm
  set ρ := 1 - 2 * q with hρ
  have hHge : ∀ x, m ≤ P.eval x := fun x => Finset.inf'_le _ (mem_univ x)
  -- `m ≤ 0`: the uniform average of a homogeneous objective of degree `k ≥ 1` vanishes
  have hm0 : m ≤ 0 := by
    have h := expect_eval P xstar (1 / 2)
    have hk0 : (1 - 2 * (1 / 2 : ℝ)) ^ k = 0 := by
      rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num]
      exact zero_pow (by omega)
    rw [hk0, zero_mul] at h
    have hlow : ∑ t : Cube n, flipWeight (1 / 2) t * m
        ≤ ∑ t : Cube n, flipWeight (1 / 2) t * P.eval (odot xstar t) :=
      Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hHge _) (flipWeight_nonneg _ (by norm_num) (by norm_num) t)
    rw [← Finset.sum_mul, flipWeight_sum, one_mul, h] at hlow
    exact hlow
  have hρ1 : ρ ^ k ≤ 1 := by
    have habs : |ρ| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc ρ ^ k ≤ |ρ ^ k| := le_abs_self _
      _ = |ρ| ^ k := abs_pow ρ k
      _ ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
  have hexp := expect_eval P xstar q
  rw [hxstar] at hexp
  -- complement of the event
  set E := univ.filter fun t : Cube n => P.eval (odot xstar t) ≤ (1 - η) * m with hE
  have hsplit : flipProb q E = 1 - ∑ t ∈ univ.filter (fun t : Cube n =>
      ¬ P.eval (odot xstar t) ≤ (1 - η) * m), flipWeight q t := by
    unfold flipProb
    have := Finset.sum_filter_add_sum_filter_not univ
      (fun t : Cube n => P.eval (odot xstar t) ≤ (1 - η) * m) (flipWeight q)
    rw [flipWeight_sum] at this
    linarith
  rw [hsplit]
  set Ec := univ.filter (fun t : Cube n => ¬ P.eval (odot xstar t) ≤ (1 - η) * m) with hEc
  have hw0 := flipWeight_nonneg (n := n) q hq0 hq1
  -- the expected excess `E[H(X) - m] = (1 - ρ^k)(-m)`
  have hY : ∑ t : Cube n, flipWeight q t * (P.eval (odot xstar t) - m) = (1 - ρ ^ k) * (-m) := by
    have h1 : ∑ t : Cube n, flipWeight q t * (P.eval (odot xstar t) - m)
        = ∑ t : Cube n, flipWeight q t * P.eval (odot xstar t)
          - (∑ t : Cube n, flipWeight q t) * m := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h1, hexp, flipWeight_sum]
    ring
  have hYEc : ∑ t ∈ Ec, flipWeight q t * (P.eval (odot xstar t) - m) ≤ (1 - ρ ^ k) * (-m) := by
    rw [← hY]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ =>
      mul_nonneg (hw0 t) (by linarith [hHge (odot xstar t)])
  rcases lt_or_eq_of_le hm0 with hneg | hzero
  · -- `m < 0`: Markov's inequality
    have hlow : ∑ t ∈ Ec, flipWeight q t * (η * (-m))
        ≤ ∑ t ∈ Ec, flipWeight q t * (P.eval (odot xstar t) - m) := by
      refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hw0 t)
      have ht' := (Finset.mem_filter.mp ht).2
      push_neg at ht'
      linarith
    rw [← Finset.sum_mul] at hlow
    have hmpos : 0 < -m := by linarith
    have key : (∑ t ∈ Ec, flipWeight q t) * η ≤ 1 - ρ ^ k := by
      have := hlow.trans hYEc
      have h2 : (∑ t ∈ Ec, flipWeight q t) * η * (-m) ≤ (1 - ρ ^ k) * (-m) := by
        linarith
      exact le_of_mul_le_mul_right h2 hmpos
    have : ∑ t ∈ Ec, flipWeight q t ≤ (1 - ρ ^ k) / η := by
      rw [le_div_iff₀ hη0]
      exact key
    linarith
  · -- `m = 0`: the excess vanishes on the support, so the complement has mass zero
    have hzero' : m = 0 := hzero
    have hEc0 : ∑ t ∈ Ec, flipWeight q t = 0 := by
      have hY0 : ∑ t ∈ Ec, flipWeight q t * (P.eval (odot xstar t) - m) = 0 := by
        apply le_antisymm
        · rw [hzero'] at hYEc ⊢
          simpa using hYEc
        · exact Finset.sum_nonneg fun t _ => mul_nonneg (hw0 t) (by linarith [hHge (odot xstar t)])
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        mul_nonneg (hw0 t) (by linarith [hHge (odot xstar t)])).mp hY0
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht' := (Finset.mem_filter.mp ht).2
      have hpos : 0 < P.eval (odot xstar t) - m := by
        rw [hzero'] at ht' ⊢
        push_neg at ht'
        linarith
      have := hterm t ht
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    rw [hEc0]
    have : 0 ≤ (1 - ρ ^ k) / η := div_nonneg (by linarith) hη0.le
    linarith
