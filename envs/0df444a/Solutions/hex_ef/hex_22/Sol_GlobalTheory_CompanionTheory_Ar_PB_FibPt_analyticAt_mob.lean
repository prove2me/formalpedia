-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibPt.analyticAt_mob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:20.797483+00:00
-- url     : https://prove2.me/submissions/aeb48b48-7acb-4fa8-a4bd-dbc376fbe26e

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_f9.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineMongeAmpereNormalizedStatement
import Definitions.hex_fe.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHolomorphicNormalFrameStatement
import Definitions.hex_b1.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalUnitaryNormalFrame2x2Statement
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralNormSqMobDMulCompMobStatement
import Definitions.hex_f0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPairStatement
import Definitions.hex_f9.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtMobiusDetJacobianEqStatement
import Definitions.hex_9d.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusPairAnalyticDetJacobianEqStatement
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineMongeAmpereIntegral
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_entry
import Theorems.hex_9d.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_coord
import Theorems.hex_0f.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_den
import Theorems.hex_0d.hex_23.Thm_PositivityTheory_Xgp_fib_hess_J_add
import Theorems.hex_b7.hex_35.Thm_PositivityTheory_Xgp_fib_hess_J_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibPt
namespace GlobalTheory.CompanionTheory.Ar.PB.FibPt
theorem _root_.solution {D d : ℕ} (g : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hg : ∀ p q, Differentiable ℂ fun y' => g y' p q) {T : (Fin D → ℂ) → (Fin d → ℂ)} {z₀ : Fin D → ℂ}
    (hT : AnalyticAt ℂ T z₀) (i : Fin D) (hd : den (g (T z₀)) (z₀ i) ≠ 0) :
    AnalyticAt ℂ (fun z => mob (g (T z)) (z i)) z₀ :=
  ((analyticAt_entry g hg hT 1 0).add ((analyticAt_entry g hg hT 1 1).mul (analyticAt_coord i z₀))).div
    (analyticAt_den g hg hT i) hd
end GlobalTheory.CompanionTheory.Ar.PB.FibPt
