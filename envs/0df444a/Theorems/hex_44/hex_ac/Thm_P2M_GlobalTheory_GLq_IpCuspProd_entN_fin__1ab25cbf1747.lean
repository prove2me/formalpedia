-- Prove2me | Theorems.hex_44.hex_ac.Thm_P2M_GlobalTheory_GLq_IpCuspProd_entN_fin__1ab25cbf1747
-- name    : P2M_GlobalTheory_GLq_IpCuspProd_entN_fin__1ab25cbf1747
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:13:41.680181+00:00
-- url     : https://prove2.me/theorems/44ac5260-1324-52cf-99d1-c7d3df871d95
-- title:
--   P2 M Global Theory GLq Ip Cusp Prod ent N fin  1ab25cbf1747: P2 M Global Theory GLq Ip Cusp Prod ent N fin  1ab25cbf1747
-- statement:
--   The P2 M Global Theory GLq Ip Cusp Prod ent N fin  1ab25cbf1747 construction uses the P2 M Global Theory GLq Ip Cusp Prod ent N fin  1ab25cbf1747 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean#L97-L99

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubsetStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.IpCuspProd
variable {g : ℕ} [Fact g.Prime]

theorem P2M_GlobalTheory_GLq_IpCuspProd_entN_fin__1ab25cbf1747 {n : ℕ} (M : Mt g n) (u v : Fin n) : entN M u v = M u v := by sorry

alias «GlobalTheory».«GLq».«IpCuspProd».«entN_fin'» := P2M_GlobalTheory_GLq_IpCuspProd_entN_fin__1ab25cbf1747
