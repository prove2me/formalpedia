-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertIntegratedTailCappedMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:36:26.600828+00:00
-- url     : https://prove2.me/submissions/0867f83d-8554-4c21-aaae-fafc156edc6a

import Theorems.hex_b2.hex_71.Thm_AvramDividend_Classical_excursion_ladder_tail_tonelli_formula
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Integrated positive jump tails equal the capped first moment. -/
theorem solution (mu : Measure Real) [SFinite mu] (x : Real) :
    (∫⁻ y in Ioo 0 x, mu (Ioi y) ∂volume) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (min x u) ∂mu := by
  let w : Real → ENNReal := (Iio x).indicator (fun _ => 1)
  have hw : Measurable w := measurable_const.indicator measurableSet_Iio
  have h := AvramDividend.Classical.excursion_ladder_tail_tonelli_formula
    mu w (fun _ => 1) hw measurable_const
  have hL : (∫⁻ t : Real, (Ioi (0 : Real)).indicator w t *
      (∫⁻ z in Ioi t, (1 : ENNReal) ∂mu) ∂volume) =
      ∫⁻ y in Ioo 0 x, mu (Ioi y) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro t
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
    by_cases ht : 0 < t <;> by_cases htx : t < x <;>
      simp [w,Set.indicator,ht,htx,mem_Ioi,mem_Iio,mem_Ioo]
  have hR : (∫⁻ z : Real, (1 : ENNReal) *
      (∫⁻ t in Ioo (0 : Real) z, w t ∂volume) ∂mu) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (min x u) ∂mu := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro z
    rw [one_mul]
    have he : (∫⁻ t in Ioo (0 : Real) z, w t ∂volume) =
        volume (Ioo 0 (min x z)) := by
      rw [show w = (Iio x).indicator (fun _ => (1 : ENNReal)) from rfl,
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        lintegral_const, Measure.restrict_apply_univ, one_mul]
      congr 1
      ext t
      simp [and_assoc,and_comm]
    rw [he,Real.volume_Ioo,sub_zero]
    by_cases hz : 0 < z
    · simp [Set.indicator,hz]
    · rw [Set.indicator_of_notMem (show z ∉ Ioi (0 : Real) from hz)]
      exact ENNReal.ofReal_eq_zero.mpr ((min_le_right x z).trans (le_of_not_gt hz))
  exact hL.symm.trans (h.trans hR)
