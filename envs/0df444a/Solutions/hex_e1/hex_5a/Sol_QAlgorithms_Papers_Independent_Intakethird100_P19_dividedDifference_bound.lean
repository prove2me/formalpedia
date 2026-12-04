-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P19.dividedDifference_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:31:16.677489+00:00
-- url     : https://prove2.me/submissions/e52ab452-08e9-47ae-98ce-757332e6ed56

import Definitions.hex_79.hex_1e.Def_QAlgorithms_Papers_Independent_Intakethird100_P19
import Theorems.hex_9c.hex_fc.Thm_QAlgorithms_Papers_Independent_Intakethird100_P19_renyiQuotient_bound
set_option maxHeartbeats 1200000
noncomputable section

open QAlgorithms QAlgorithms.Entanglement Filter

open scoped Matrix ComplexOrder ComplexConjugate ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Intakethird100.P19

open QAlgorithms.Papers.Independent.Information100.P21 (Op FiniteLOCC)

open QAlgorithms.Papers.Independent.Information100.P19 (Bip)

open QAlgorithms.Papers.Independent.Information100.P69 (CP)

open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

open QAlgorithms.Papers.Independent.Dependency50.P19 (epr)

/-- Lemma 22, PDF pp.28-30: divided-difference bound including p=q and alpha=2. -/
theorem solution (alpha p q : ℝ)
    (ha : (0 < alpha ∧ alpha < 1) ∨ (1 < alpha ∧ alpha ≤ 2))
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) :
    let z := Real.sqrt (p * q) / (1 - alpha) *
      powerDividedDifference alpha (Real.rpow p (1 / alpha)) (Real.rpow q (1 / alpha))
    0 ≤ z ∧ z ≤ 1 := by
  have hα : 0 < alpha := by rcases ha with h | h <;> linarith [h.1]
  have h1 : 1-alpha ≠ 0 := by rcases ha with h | h <;> linarith [h.1,h.2]
  have ht : 0 < 1/alpha := by positivity
  by_cases he : p=q
  · subst q
    have hroot : Real.sqrt (p*p)=p := by rw [←sq, Real.sqrt_sq hp.le]
    simp only [powerDividedDifference,if_pos rfl,hroot]
    change 0 ≤ p/(1-alpha)*((1-alpha)*(p^(1/alpha))^(-alpha)) ∧ p/(1-alpha)*((1-alpha)*(p^(1/alpha))^(-alpha)) ≤ 1
    rw [←Real.rpow_mul hp.le,show 1/alpha*(-alpha)= -1 by field_simp [hα.ne'],Real.rpow_neg_one]
    have hv : p/(1-alpha)*((1-alpha)*p⁻¹)=1 := by field_simp [h1,hp.ne']
    rw [hv]; norm_num
  let x := Real.rpow p (1/alpha)
  let y := Real.rpow q (1/alpha)
  have hx : 0 < x := Real.rpow_pos_of_pos hp _
  have hy : 0 < y := Real.rpow_pos_of_pos hq _
  have hxy : x ≠ y := by
    rcases lt_or_gt_of_ne he with h | h
    · exact (Real.rpow_lt_rpow hp.le h ht).ne
    · exact (Real.rpow_lt_rpow hq.le h ht).ne'
  change 0 ≤ Real.sqrt (p*q)/(1-alpha)*powerDividedDifference alpha x y ∧ Real.sqrt (p*q)/(1-alpha)*powerDividedDifference alpha x y ≤ 1
  simp only [powerDividedDifference, if_neg hxy]
  by_cases ha2 : alpha=2
  · subst alpha
    have hp2 : x=Real.sqrt p := by simp only [Real.sqrt_eq_rpow]; rfl
    have hq2 : y=Real.sqrt q := by simp only [Real.sqrt_eq_rpow]; rfl
    have hroot : Real.sqrt (p*q)=x*y := by rw [hp2,hq2,Real.sqrt_mul hp.le]
    have hv : Real.sqrt (p*q)/(1-2:ℝ)*((Real.rpow x (1-2)-Real.rpow y (1-2))/(x-y))=1 := by
      change Real.sqrt (p*q)/(1-2:ℝ)*((x^(1-2:ℝ)-y^(1-2:ℝ))/(x-y))=1
      rw [hroot,show (1-2:ℝ)= -1 by norm_num,Real.rpow_neg_one,Real.rpow_neg_one]
      field_simp [hx.ne',hy.ne',sub_ne_zero.mpr hxy] <;> ring
    change 0 ≤ Real.sqrt (p*q)/(1-2:ℝ)*((Real.rpow x (1-2)-Real.rpow y (1-2))/(x-y)) ∧ Real.sqrt (p*q)/(1-2:ℝ)*((Real.rpow x (1-2)-Real.rpow y (1-2))/(x-y)) ≤ 1
    rw [hv]; norm_num
  · have ha' : (0 < alpha ∧ alpha < 1) ∨ (1 < alpha ∧ alpha < 2) := by
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1,lt_of_le_of_ne h.2 ha2⟩
    constructor
    · have positiveCase (u v : ℝ) (hu : 0 < u) (huv : u < v) :
          0 ≤ Real.sqrt (p*q)/(1-alpha)*((Real.rpow v (1-alpha)-Real.rpow u (1-alpha))/(v-u)) := by
        rcases ha' with h | h
        · have hr : 0 < 1-alpha := by linarith [h.2]
          exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le) (div_nonneg (sub_nonneg.mpr (Real.rpow_lt_rpow hu.le huv hr).le) (sub_nonneg.mpr huv.le))
        · have hr : 1-alpha < 0 := by linarith [h.1]
          exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hr.le) (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.rpow_lt_rpow_of_neg hu huv hr).le) (sub_nonneg.mpr huv.le))
      rcases lt_or_gt_of_ne hxy with h | h
      · have swap : (Real.rpow x (1-alpha)-Real.rpow y (1-alpha))/(x-y) = (Real.rpow y (1-alpha)-Real.rpow x (1-alpha))/(y-x) := by
          rw [show Real.rpow x (1-alpha)-Real.rpow y (1-alpha) = -(Real.rpow y (1-alpha)-Real.rpow x (1-alpha)) by ring, show x-y= -(y-x) by ring,neg_div_neg_eq]
        rw [swap]
        exact positiveCase x y hx h
      · exact positiveCase y x hy h
    · have poweq (z : ℝ) (hz : 0 < z) : Real.rpow (Real.rpow z (1/alpha)) (1-alpha)=Real.rpow z ((1-alpha)/alpha) := by
        change (z^(1/alpha))^(1-alpha)=z^((1-alpha)/alpha)
        rw [←Real.rpow_mul hz.le]; congr 1; ring
      simpa only [x,y,poweq p hp,poweq q hq] using (renyiQuotient_bound alpha p q ha' hp hp1 hq hq1 he)
