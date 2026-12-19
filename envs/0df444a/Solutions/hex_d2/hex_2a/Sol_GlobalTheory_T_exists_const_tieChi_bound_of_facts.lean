-- Prove2me | solution 1 for GlobalTheory.T.exists_const_tieChi_bound_of_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:36:18.541375+00:00
-- url     : https://prove2.me/submissions/7fc4f5bd-5388-45ea-9cff-6028a93eb136

import Definitions.hex_68.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtraBoundOfTwistingEigenFactsStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_c8.hex_26.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceFacts
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Definitions.hex_dd.hex_ba.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsExtraAlt
import Definitions.hex_ac.hex_23.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExtraBoundOfTwistingEigenFacts
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e3.hex_d3.Thm_GlobalTheory_ClosingLocalInputs_main_alt_alt
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ca.hex_9a.Thm_GlobalTheory_CutAtGood_main_alt_alt
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_81.hex_51.Thm_GlobalTheory_ExtraFromFacts_main_alt_alt
import Theorems.hex_29.hex_88.Thm_GlobalTheory_NormFromFacts_main_alt_alt
import Theorems.hex_fb.hex_a2.Thm_GlobalTheory_PassOp_main_alt_alt
import Theorems.hex_ce.hex_51.Thm_GlobalTheory_Pass_ResidualSpan_main_alt_alt
import Theorems.hex_d3.hex_6b.Thm_GlobalTheory_StepGlobalPf_main_alt_alt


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses₂ → ∃ (C : ℝ) (CT : ℕ), 0 ≤ C ∧ ∀ (D : D7) (nch : NChoice D), _root_.GlobalTheory.NFacts.NormChoiceFacts D nch → (PairedCharacterCondition.tieChi (D := D) ∧ (∃ Q : PairedCharacterCondition.Pend (D), PairedCharacterCondition.admDZ Q ∧ GlobalTheory.Pass.EigSpan Q) ∧ GlobalTheory.Pass.TieInePoly (D) ∧ GlobalTheory.TypeLeaf.SerLoc (D)) → _root_.GlobalTheory.NLink.ExtraAlt D C CT := by
  first | exact @_root_.GlobalTheory.ExtraFromFacts.main_alt_alt | exact _root_.GlobalTheory.ExtraFromFacts.main_alt_alt | (intros; apply _root_.GlobalTheory.ExtraFromFacts.main_alt_alt <;> assumption)
end _root_.GlobalTheory.T
