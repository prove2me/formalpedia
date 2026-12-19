-- Prove2me | Theorems.hex_1e.hex_45.Thm_GlobalTheory_TheoremBQD_main_alt_alt
-- name    : GlobalTheory.TheoremBQD.main_alt_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:42:10.535368+00:00
-- url     : https://prove2.me/theorems/1e455888-2bc0-53ab-a87f-b7542df59099
-- title:
--   Theorem BQD: main alt alt
-- statement:
--   The Theorem BQD construction uses the main alt alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/MainOfAltAlt.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/MainOfAltAlt.lean#L55-L56

import Definitions.hex_29.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolynomialBoundSetup
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Definitions.hex_c8.hex_ae.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsMoreExtraStatement
import Definitions.hex_c8.hex_26.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceFacts
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_2e.hex_35.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SetPointGood
import Definitions.hex_7f.hex_f0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HoldsAll
import Definitions.hex_14.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsFurtherSideStatement
import Definitions.hex_f5.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MainOfAltAlt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_BridgeAdmDict_main_alt_alt
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_CrysChiOne_main_alt_alt
import Theorems.hex_db.hex_e8.Thm_GlobalTheory_CrysFromGTwo_main_alt_alt
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_1a.hex_08.Thm_GlobalTheory_DualTwistCrys_main_alt_alt
import Theorems.hex_82.hex_98.Thm_GlobalTheory_GTwoTheta_main_alt_alt
import Theorems.hex_ce.hex_fa.Thm_GlobalTheory_HostJumpWin_main_alt_alt
import Theorems.hex_4e.hex_98.Thm_GlobalTheory_HubFon_main_alt_alt
import Theorems.hex_97.hex_cf.Thm_GlobalTheory_HubX_Assembly_main_alt_alt
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_75.hex_c7.Thm_GlobalTheory_SetPtOff_main_alt_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.TheoremBQD
open MvPolynomial

theorem GlobalTheory.TheoremBQD.main_alt_alt : ∃ (constantFirstHub : ℝ) (Q : MvPolynomial (Fin 3) ℕ), Hypotheses₂ → ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ), _root_.GlobalTheory.NLink.SetupAlt L nch HW X C₂ → EmbeddingTypeJumps.Conclusion2 X.ρ L constantFirstHub Q := by sorry
