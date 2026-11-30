-- Prove2me | Theorems.hex_31.hex_b6.Thm_GlobalTheory_map_ratCast_inv
-- name    : GlobalTheory.map_ratCast_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:28:43.034861+00:00
-- url     : https://prove2.me/theorems/31b6426d-7333-46b5-82dd-0e5fff7875c0
-- title:
--   Global Theory: map rat Cast inv
-- statement:
--   The Global Theory construction uses the map rat Cast inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L20-L28

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]

theorem GlobalTheory.map_ratCast_inv {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℚ) :
    (B⁻¹).map (Rat.castHom ℝ) = (B.map (Rat.castHom ℝ))⁻¹ := by sorry
