-- Prove2me | Theorems.hex_07.hex_97.Thm_UpperTheory_Reformulated_B_Qk41_precomplete_of_pow_le
-- name    : UpperTheory.Reformulated.B.Qk41.precomplete_of_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:58.275413+00:00
-- url     : https://prove2.me/theorems/0797c715-f3a5-4384-8b8f-4ad061739817
-- title:
--   Qk41: precomplete of pow le
-- statement:
--   The Qk41 construction uses the precomplete of pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PrecompleteOfPowLe.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PrecompleteOfPowLe.lean#L3-L15

import Mathlib
import Definitions.hex_bb.hex_53.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PrecompleteOfPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk41.precomplete_of_pow_le :
    ∀ {A : Type} [inst : CommRing A]
    {I J : Ideal A}, J ≤ I → ∀ {e : ℕ}, I ^ e ≤ J → ∀ [IsPrecomplete J A], IsPrecomplete I A := by sorry
