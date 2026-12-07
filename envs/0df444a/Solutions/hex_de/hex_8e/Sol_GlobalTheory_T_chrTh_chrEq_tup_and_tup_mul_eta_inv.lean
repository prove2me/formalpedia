-- Prove2me | solution 1 for GlobalTheory.T.chrTh_chrEq_tup_and_tup_mul_eta_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:16.018165+00:00
-- url     : https://prove2.me/submissions/05437578-3670-4ee4-bdd9-f7a362bcda29

import Definitions.hex_96.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LiftedCharactersAgreeStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CharacterChoiceData
import Definitions.hex_ad.hex_75.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_WeilChars
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_21.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_WeilCharsStatement
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_99.Thm_GlobalTheory_WeilDatumChars_weil_chars_alt
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (D : D7) (P : _root_.GlobalTheory.NPin.CharacterChoiceData hL D) (X : GlobalTheory.NJoin.RealAt D P.cf P.C P.tp) (A : GlobalTheory.NJoin.Agree X P.M P.rep) (i : D.nd.Loc) (j : Fin D.R.m) (hj : j.1 + 1 = D.nd.j i), Formalism.IndefR.Links.ChrEq (Formalism.IndefR.Lift.chrTh (X.R.toLevCh.mu (X.tupT (D.nd.mu i))) X.R.eta (j.1 + 1)).1 (P.tp.tup (D.nd.mu i) j) ∧ Formalism.IndefR.Links.ChrEq (Formalism.IndefR.Lift.chrTh (X.R.toLevCh.mu (X.tupT (D.nd.mu i))) X.R.eta (j.1 + 1)).2 (P.tp.tup (D.nd.mu i) j * P.cf.eta⁻¹) := by
  first | exact @_root_.GlobalTheory.WeilDatumChars.weil_chars_alt | exact _root_.GlobalTheory.WeilDatumChars.weil_chars_alt | (intros; apply _root_.GlobalTheory.WeilDatumChars.weil_chars_alt <;> assumption)
end _root_.GlobalTheory.T
