-- Prove2me | Theorems.hex_1e.hex_db.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpLinearMap_surjective
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.signedLpLinearMap_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:05:40.180194+00:00
-- url     : https://prove2.me/theorems/1edb56b8-e6c5-509f-93c5-1dd4ba8cc083
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: signed Lp Linear Map surjective
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the signed Lp Linear Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L30-L33
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L30-L33

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.signedLpLinearMap_surjective {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual) :
    Function.Surjective (signedLpLinearMap Q Qdual hsym) := by sorry
