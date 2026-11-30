-- Prove2me | Theorems.hex_38.hex_7d.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_horizonCoordinates_card
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.horizonCoordinates_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:17:17.715133+00:00
-- url     : https://prove2.me/theorems/387d9e63-7781-45cd-b2a3-a50f31081a38
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: horizon Coordinates card
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the horizon Coordinates card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PhysicalLower.lean#L10-L14
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PhysicalLower.lean#L10-L14

import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerS5A2Envelope.horizonCoordinates_card (d T : ℕ) (hTd : T ≤ d) :
    (horizonCoordinates d T hTd).card = T := by sorry
