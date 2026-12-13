-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exponentialClockTruncation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:59:57.298957+00:00
-- url     : https://prove2.me/submissions/ad80b488-6d72-45a7-be68-8d3e570dc480

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

theorem solution (q : ℝ) (hq : 0 ≤ q) (K : ℝ≥0) (T : ℝ≥0∞) :
    let c := Real.exp (-q*(min T (K : ℝ≥0∞)).toReal)
    let g := if T < ∞ then Real.exp (-q*T.toReal) else 0
    0 ≤ g ∧ g ≤ c ∧ c ≤ 1 ∧ c-g ≤ Real.exp (-q*(K : ℝ)) := by
  let c := Real.exp (-q*(min T (K : ℝ≥0∞)).toReal)
  let g := if T < ∞ then Real.exp (-q*T.toReal) else 0
  change 0 ≤ g ∧ g ≤ c ∧ c ≤ 1 ∧ c-g ≤ _
  have hn : 0 ≤ g := by dsimp [g]; split <;> positivity
  have hi : c ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
  by_cases h : T ≤ (K : ℝ≥0∞)
  · have hfin := h.trans_lt ENNReal.coe_lt_top
    have hE : g = c := by simp [g,c,hfin,min_eq_left h]
    rw [← hE,sub_self]
    exact ⟨hn,le_rfl,hE ▸ hi,(Real.exp_pos _).le⟩
  · have hC : c = Real.exp (-q*(K : ℝ)) := by
      simp [c,min_eq_right (le_of_not_ge h)]
    refine ⟨hn,?_,hi,?_⟩
    · rw [hC]
      by_cases hT : T < ∞
      · simp only [g,if_pos hT]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hq)
        exact ENNReal.coe_toReal K ▸ ENNReal.toReal_mono hT.ne (le_of_not_ge h)
      · rw [show g = 0 from if_neg hT]
        exact (Real.exp_pos _).le
    · exact (sub_le_self c hn).trans hC.le
