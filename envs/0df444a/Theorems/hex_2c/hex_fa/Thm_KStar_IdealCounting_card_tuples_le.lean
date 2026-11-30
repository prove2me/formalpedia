-- Prove2me | Theorems.hex_2c.hex_fa.Thm_KStar_IdealCounting_card_tuples_le
-- name    : KStar.IdealCounting.card_tuples_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:38.688922+00:00
-- url     : https://prove2.me/theorems/2cfa0b0f-bab5-4b79-b109-37dc9cb68a38
-- title:
--   Ideal Counting: card tuples le
-- statement:
--   The Ideal Counting construction uses the card tuples le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealCounting/ClassA.lean#L27-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealCounting/ClassA.lean#L27-L75

import Mathlib
import Definitions.hex_08.hex_f8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.IdealCounting
open Finset

theorem KStar.IdealCounting.card_tuples_le (n M : ℕ) (hM : 1 ≤ M) :
    (((Fintype.piFinset fun _ : Fin (n + 1) => Icc 1 M).filter
      (fun a => ∏ i, a i ≤ M)).card : ℝ) ≤ M * (1 + Real.log M) ^ n := by sorry
