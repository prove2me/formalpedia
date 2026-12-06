-- Prove2me | Theorems.hex_20.hex_75.Thm_GlobalTheory_T_colon_pow_mul_cancel_fg_fractional
-- name    : GlobalTheory.T.colon_pow_mul_cancel_fg_fractional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:52:16.98783+00:00
-- url     : https://prove2.me/theorems/207517cd-d9e1-5c01-b987-a3b05eeef490
-- title:
--   T: colon pow mul cancel fg fractional
-- statement:
--   The T construction uses the colon pow mul cancel fg fractional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColonPowMulCancelFgFractionalStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColonPowMulCancelFgFractionalStatement.lean#L8-L11

import Mathlib
import Definitions.hex_5d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColonPowMulCancelFgFractional
import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_51.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColonPowMulCancelFgFractionalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.colon_pow_mul_cancel_fg_fractional : ∀ {K : Type} [Field K] [NumberField K] (𝔟 : Submodule (𝓞 K) K), 𝔟.FG → 𝔟 ≠ ⊥ →
    ∀ (p : ℕ) (A N : Submodule (𝓞 K) K),
    (𝔟 ^ p * N).colon ((𝔟 ^ p * A : Submodule (𝓞 K) K) : Set K) = N.colon (A : Set K) := by sorry
