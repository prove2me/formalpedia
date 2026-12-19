-- Prove2me | solution 1 for CVQKD.Parallel.SourceReplacement.densityIntegral_transport
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:18.210662+00:00
-- url     : https://prove2.me/submissions/ded1d2e5-981d-4ab7-a4de-d93d7c231eec

import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_7d.hex_7e.Def_CVQKD_Parallel_SourceReplacement_Regrouping_GaussExt
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section

/-! Equality of complete classical/Eve outputs when PM is sampled in its native
modulation coordinates, including arbitrary common measurable event processing. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem solution (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y)
    {c : ℝ} (hc : 0 < c) (he : Measure.map e μ = ENNReal.ofReal c⁻¹ • ν)
    (f : Y → HermitianTC E) :
    densityIntegral (fun x => c • f (e x)) μ = densityIntegral f ν := by
  have ha : ambientIntegral (fun x => c • f (e x)) μ = ambientIntegral f ν := by
    unfold ambientIntegral
    simp only [map_smul, integral_smul]
    rw [← integral_map_equiv e (fun y => operator (f y)), he, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  simp only [densityIntegral, ha]
