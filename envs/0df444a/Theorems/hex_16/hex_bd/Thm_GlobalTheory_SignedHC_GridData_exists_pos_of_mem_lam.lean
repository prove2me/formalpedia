-- Prove2me | Theorems.hex_16.hex_bd.Thm_GlobalTheory_SignedHC_GridData_exists_pos_of_mem_lam
-- name    : GlobalTheory.SignedHC.GridData.exists_pos_of_mem_lam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:39.710222+00:00
-- url     : https://prove2.me/theorems/16bd7e0e-b153-5038-bc12-0d2646994b4d
-- title:
--   Grid Data: exists pos of mem lam
-- statement:
--   The Grid Data construction uses the exists pos of mem lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InterlacedSignedParameters.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InterlacedSignedParameters.lean#L65-L80

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_e5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InterlacedSignedParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData

theorem GlobalTheory.SignedHC.GridData.exists_pos_of_mem_lam (G : GridData) {x : ℚ × Bool} (hx : x ∈ G.lam) :
    ∃ p ≤ 2 * G.m + 2 * (G.k - 1), x.1 = G.mergedDecreasingWordPiZeroDZero p ∧ (!x.2) = G.mergedDecreasingWordParity p := by sorry
