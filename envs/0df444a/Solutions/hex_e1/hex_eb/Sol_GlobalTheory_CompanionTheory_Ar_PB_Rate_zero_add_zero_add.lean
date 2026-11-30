-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Rate.zero_add_zero_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:37:22.685132+00:00
-- url     : https://prove2.me/submissions/c07b349b-1d0d-4c1b-b018-5fcf64074a17

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Definitions.hex_b9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereRegularizationLogLogBound
import Theorems.hex_2f.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_Rate_locPot_eq
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Rate
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.PB.Rate
theorem _root_.solution (Θ : LocPot X) :
    LocPot.ofFun (0 : X → ℝ) + LocPot.ofFun (0 : X → ℝ) + Θ = Θ := by
  refine locPot_eq ?_ ?_
  · funext x
    show ((Set.univ : Set X) ∩ Set.univ) ∩ Θ.U x = Θ.U x
    simp
  · funext x y
    show (0 : ℝ) + 0 + Θ.φ x y = Θ.φ x y
    simp
end GlobalTheory.CompanionTheory.Ar.PB.Rate
