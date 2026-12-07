-- Prove2me | solution 1 for GlobalTheory.T.schwartz_bruhat_plane_right_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:31.739663+00:00
-- url     : https://prove2.me/submissions/94da224b-b6e5-4ef5-a8f5-0c138bb1a635

import Mathlib
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_ee.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatPlaneRightTranslate
import Definitions.hex_ef.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatPlaneRightTranslateStatement
import Theorems.hex_70.hex_c2.Thm_GlobalTheory_CompanionTheory_WS_Comp_isSB_comp_rowAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (Ψ : F × F → ℂ), GlobalTheory.CompanionTheory.WS.IsSB Ψ → ∀ g : GL (Fin 2) F, GlobalTheory.CompanionTheory.WS.IsSB (Ψ ∘ GlobalTheory.CompanionTheory.WS.rowAct g) := by
  first | exact @GlobalTheory.CompanionTheory.WS.Comp.isSB_comp_rowAct | exact GlobalTheory.CompanionTheory.WS.Comp.isSB_comp_rowAct | (intros; apply GlobalTheory.CompanionTheory.WS.Comp.isSB_comp_rowAct <;> assumption) | exact @GlobalTheory.CompanionTheory.WS.Comp.isSB_comp_rowAct | exact GlobalTheory.CompanionTheory.WS.Comp.isSB_comp_rowAct | (intros; apply GlobalTheory.CompanionTheory.WS.Comp.isSB_comp_rowAct <;> assumption) | exact @GlobalTheory.CompanionTheory.WS.Comp.continuous_rowAct | exact GlobalTheory.CompanionTheory.WS.Comp.continuous_rowAct | (intros; apply GlobalTheory.CompanionTheory.WS.Comp.continuous_rowAct <;> assumption) | exact @GlobalTheory.CompanionTheory.WS.Comp.rowAct_one | exact GlobalTheory.CompanionTheory.WS.Comp.rowAct_one | (intros; apply GlobalTheory.CompanionTheory.WS.Comp.rowAct_one <;> assumption) | exact @GlobalTheory.CompanionTheory.WS.Comp.rowAct_rowAct | exact GlobalTheory.CompanionTheory.WS.Comp.rowAct_rowAct | (intros; apply GlobalTheory.CompanionTheory.WS.Comp.rowAct_rowAct <;> assumption)
end _root_.GlobalTheory.T
