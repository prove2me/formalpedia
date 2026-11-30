-- Prove2me | solution 1 for GlobalTheory.ParabolicCoord.map_withDensity_mul_right_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:49:32.282286+00:00
-- url     : https://prove2.me/submissions/4b88b22e-100f-4379-84f2-778bf05e7f64

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_8a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientInvariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ParabolicCoord
namespace GlobalTheory.ParabolicCoord
theorem _root_.solution {T : Type} [CommGroup T] [MeasurableSpace T]
    [MeasurableMul T] [MeasurableInv T] (μT : Measure T) [μT.IsMulRightInvariant]
    (δ : T →* ℝ≥0) (hδ : Measurable δ) (s : T) :
    (μT.withDensity fun t => ((δ t : ℝ≥0) : ℝ≥0∞)).map (fun t => t * s⁻¹)
      = ((δ s : ℝ≥0) : ℝ≥0∞) • μT.withDensity fun t => ((δ t : ℝ≥0) : ℝ≥0∞) := by
  have hd : Measurable fun t => ((δ t : ℝ≥0) : ℝ≥0∞) := hδ.coe_nnreal_ennreal
  ext A hA
  have hφ : Measurable fun t : T => t * s⁻¹ := measurable_mul_const _
  rw [Measure.map_apply hφ hA, withDensity_apply _ (hφ hA), Measure.smul_apply,
    withDensity_apply _ hA, smul_eq_mul, ← lintegral_indicator (hφ hA),
    ← lintegral_indicator hA, ← lintegral_const_mul _ (hd.indicator hA)]
  rw [← lintegral_mul_right_eq_self _ s]
  congr 1
  ext u
  by_cases hu : u ∈ A
  · have : u * s ∈ (fun t => t * s⁻¹) ⁻¹' A := by simpa using hu
    rw [Set.indicator_of_mem this, Set.indicator_of_mem hu, map_mul]
    push_cast; ring
  · have : u * s ∉ (fun t => t * s⁻¹) ⁻¹' A := by simpa using hu
    rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hu, mul_zero]
end GlobalTheory.ParabolicCoord
