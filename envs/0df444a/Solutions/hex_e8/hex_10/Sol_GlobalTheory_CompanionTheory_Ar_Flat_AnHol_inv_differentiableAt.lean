-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.AnHol.inv_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:56:37.768047+00:00
-- url     : https://prove2.me/submissions/cb0c3180-9c44-4fe3-8043-f94d58ab833d

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_73.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameOneStatement
import Definitions.hex_0e.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodEigenFrame
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibilityStatement
import Definitions.hex_79.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FcHoloDetDifferentiableAt
import Definitions.hex_9f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnExponentialFrameMatrix
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_c6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFramesTwo
import Theorems.hex_ef.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcHolo_det_differentiableAt
import Theorems.hex_85.hex_82.Thm_GlobalTheory_HolFrameMatrix_differentiableAt_of_mul_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.AnHol
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.AnHol
theorem _root_.solution {n : ℕ} (M : (Fin m → ℂ) → Matrix (Fin n) (Fin n) ℂ) (b₀ : Fin m → ℂ)
    (hM : ∀ i j, DifferentiableAt ℂ (fun b => M b i j) b₀) (h0 : (M b₀).det ≠ 0) (i j : Fin n) :
    DifferentiableAt ℂ (fun b => (M b)⁻¹ i j) b₀ := by
  have hd := fcHolo_det_differentiableAt M b₀ hM
  refine GlobalTheory.HolFrameMatrix.differentiableAt_of_mul_eq_one (fun b => (M b)⁻¹) M b₀ hM ?_ i j
  filter_upwards [hd.continuousAt.eventually_ne h0] with b hb
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hb)
end GlobalTheory.CompanionTheory.Ar.Flat.AnHol
