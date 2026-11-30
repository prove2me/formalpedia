-- Prove2me | Theorems.hex_0c.hex_8c.Thm_GlobalTheory_T_isInterlaced_sub_single_of_spread
-- name    : GlobalTheory.T.isInterlaced_sub_single_of_spread
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:46:39.748129+00:00
-- url     : https://prove2.me/theorems/0c8c9f21-34f9-561c-ac45-9f8b1134e015
-- title:
--   T: is Interlaced sub single of spread
-- statement:
--   The T construction uses the is Interlaced sub single of spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsInterlacedSubSingleOfSpreadStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsInterlacedSubSingleOfSpreadStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsInterlacedSubSingleOfSpread
import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_ce.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsInterlacedSubSingleOfSpreadStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isInterlaced_sub_single_of_spread : ∀ {n : ℕ} {ε : Fin (n + 1) → Bool} {lam : Fin (n + 1) → ℝ} {ε' : Fin n → Bool} {mu : Fin n → ℝ}, GlobalTheory.SepReal.Interlaced ε lam ε' mu → (∀ a c, a ≠ c → 2 ≤ |lam a - lam c|) → (∀ a i, mu i < lam a → mu i + 1 < lam a) → (∀ a i, lam a ≠ mu i) → ∀ s, GlobalTheory.SepReal.Interlaced ε (lam - Pi.single s 1) ε' mu := by sorry
