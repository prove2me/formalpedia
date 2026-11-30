-- Prove2me | solution 1 for Kyprianou.Ch05.limitingJumpMeasureIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:51:24.67619+00:00
-- url     : https://prove2.me/submissions/eff7b649-b046-4e2e-9f95-d6d3d97f1e3e

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false
/-- Integrate on the triangle by the map formula and Fubini. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMass : (volume.prod Pi) {p : Real × Real | 0 < p.1 ∧ p.1 < p.2} < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ p, f p ∂(Measure.map (fun p : Real × Real => (p.2-p.1,p.1))
      ((volume.prod Pi).restrict {p : Real × Real | 0 < p.1 ∧ p.1 < p.2}))) =
      ∫ y in Ici (0 : Real), ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume := by
  classical
  let C : Set (Real × Real) := {p | 0 < p.1 ∧ p.1 < p.2}
  let T : Real × Real → Real × Real := fun p => (p.2-p.1,p.1)
  have hC : MeasurableSet C :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hT : Continuous T := by dsimp [T]; fun_prop
  have : IsFiniteMeasure ((volume.prod Pi).restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hMass⟩
  obtain ⟨M,hM,hB⟩ := hf.2
  have hi : Integrable (fun p => f (T p)) ((volume.prod Pi).restrict C) :=
    (integrable_const M).mono' (hf.1.comp hT).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB (T p))
  change (∫ p, f p ∂Measure.map T ((volume.prod Pi).restrict C)) = _
  rw [integral_map hT.measurable.aemeasurable hf.1.aestronglyMeasurable,
    ← integral_indicator hC, integral_prod _ ((integrable_indicator_iff hC).2 hi)]
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  have hn : ∀ᵐ y ∂(volume : Measure Real), y ≠ 0 := by
    exact measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : Real))
  filter_upwards [hn] with y hy
  by_cases hy0 : 0 < y
  · rw [indicator_of_mem (show y ∈ Ici (0 : Real) from hy0.le),
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with z
    have he : (y,z) ∈ C ↔ z ∈ Ioi y := by
      change (0 < y ∧ y < z) ↔ y < z
      simp [hy0]
    by_cases hz : z ∈ Ioi y
    · simp [indicator_of_mem hz,indicator_of_mem (he.mpr hz),T]
    · simp [indicator_of_notMem hz,indicator_of_notMem (fun h => hz (he.mp h))]
  · rw [indicator_of_notMem (show y ∉ Ici (0 : Real) from by
      exact fun h => hy (le_antisymm (le_of_not_gt hy0) h))]
    have hzero : ∀ z : Real, C.indicator (fun p => f (T p)) (y,z) = 0 := by
      intro z
      apply indicator_of_notMem
      exact fun h => hy0 h.1
    simp only [hzero,integral_zero]
