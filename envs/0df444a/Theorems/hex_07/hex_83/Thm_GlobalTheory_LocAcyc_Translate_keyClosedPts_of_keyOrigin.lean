-- Prove2me | Theorems.hex_07.hex_83.Thm_GlobalTheory_LocAcyc_Translate_keyClosedPts_of_keyOrigin
-- name    : GlobalTheory.LocAcyc.Translate.keyClosedPts_of_keyOrigin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:43:56.186143+00:00
-- url     : https://prove2.me/theorems/0783c306-76e3-5e17-8dad-b0fc42271f5c
-- title:
--   Translate: key Closed Pts of key Origin
-- statement:
--   The Translate construction uses the key Closed Pts of key Origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialClosedPointsOfOriginClosedFibre.lean#L60-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialClosedPointsOfOriginClosedFibre.lean#L60-L147

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_73.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootSubMemOfEvalMem
import Definitions.hex_29.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialClosedPointsOfOriginClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.LocAcyc GlobalTheory.LocAcyc.Translate

theorem GlobalTheory.LocAcyc.Translate.keyClosedPts_of_keyOrigin : GlobalTheory.LocAcyc.KeyOrigin → GlobalTheory.LocAcyc.KeyClosedPts := by sorry
