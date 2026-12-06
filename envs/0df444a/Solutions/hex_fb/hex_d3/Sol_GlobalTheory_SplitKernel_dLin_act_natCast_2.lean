-- Prove2me | solution 2 for GlobalTheory.SplitKernel.dLin_act_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:22.550222+00:00
-- url     : https://prove2.me/submissions/32b121fb-6994-470b-8561-526e2501d8a9

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_19.hex_0f.Thm_GlobalTheory_FormalMulN_dLin_add
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_FormalMulN_dLin_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitKernel
open IsLocalRing MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {V : Type} [CommRing V] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.SplitKernel
theorem _root_.solution (B : FB V d O) (N : ℕ) : dLin (B.A.act (N : O)) = (N : V) • 1 := by
  have hadd : ∀ a b, dLin (B.A.act (a + b)) = dLin (B.A.act a) + dLin (B.A.act b) := fun a b => by
    rw [B.A.add_act, GlobalTheory.FormalMulN.dLin_add B.G (B.A.const a) (B.A.const b)]
  induction N with
  | zero =>
    have := hadd 0 0
    rw [add_zero, left_eq_add] at this
    rw [Nat.cast_zero, this, Nat.cast_zero, zero_smul]
  | succ n ih =>
    rw [Nat.cast_succ, hadd, ih, B.A.one_act, GlobalTheory.FormalMulN.dLin_pt, Nat.cast_succ, add_smul, one_smul]
end GlobalTheory.SplitKernel
