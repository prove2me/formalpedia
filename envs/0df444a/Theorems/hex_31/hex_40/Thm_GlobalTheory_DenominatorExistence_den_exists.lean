-- Prove2me | Theorems.hex_31.hex_40.Thm_GlobalTheory_DenominatorExistence_den_exists
-- name    : GlobalTheory.DenominatorExistence.den_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:11.568017+00:00
-- url     : https://prove2.me/theorems/3140491c-3dae-4f6e-a77e-56ef9003b356
-- title:
--   Denominator Existence: den exists
-- statement:
--   The Denominator Existence construction uses the den exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenExists.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenExists.lean#L7-L21

import Mathlib
import Definitions.hex_d8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DenominatorExistence
open NumberField

theorem GlobalTheory.DenominatorExistence.den_exists {E : Type} [Field E] [NumberField E] (c : E) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : E) * c) := by sorry
