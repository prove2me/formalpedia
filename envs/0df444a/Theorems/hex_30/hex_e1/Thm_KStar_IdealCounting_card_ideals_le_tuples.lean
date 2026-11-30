-- Prove2me | Theorems.hex_30.hex_e1.Thm_KStar_IdealCounting_card_ideals_le_tuples
-- name    : KStar.IdealCounting.card_ideals_le_tuples
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:49.141263+00:00
-- url     : https://prove2.me/theorems/30e1db02-e86a-45ab-90f9-b02b17ee5c54
-- title:
--   Ideal Counting: card ideals le tuples
-- statement:
--   The Ideal Counting construction uses the card ideals le tuples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealCounting/ClassB.lean#L84-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealCounting/ClassB.lean#L84-L139

import Mathlib
import Definitions.hex_c2.hex_c5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.IdealCounting
open Finset NumberField

theorem KStar.IdealCounting.card_ideals_le_tuples (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ M} ≤
      ((Fintype.piFinset fun _ : Fin (Module.finrank ℚ K) => Icc 1 M).filter
        (fun a => ∏ i, a i ≤ M)).card := by sorry
