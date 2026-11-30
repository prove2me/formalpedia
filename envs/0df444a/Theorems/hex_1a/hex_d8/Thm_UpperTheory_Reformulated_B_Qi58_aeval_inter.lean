-- Prove2me | Theorems.hex_1a.hex_d8.Thm_UpperTheory_Reformulated_B_Qi58_aeval_inter
-- name    : UpperTheory.Reformulated.B.Qi58.aeval_inter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:06.117045+00:00
-- url     : https://prove2.me/theorems/1ad8241d-e556-43b3-a92d-53bf1fd27f59
-- title:
--   Qi58: aeval inter
-- statement:
--   The Qi58 construction uses the aeval inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalInterAlt.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalInterAlt.lean#L3-L23

import Mathlib
import Definitions.hex_15.hex_ba.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalInterAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi58.aeval_inter :
    ∀ {L M N : Type} [inst : Field L]
    [inst_1 : AddCommGroup M] [inst_2 : _root_.Module L M] [inst_3 : AddCommGroup N] [inst_4 : _root_.Module L N]
    (c : M →ₗ[L] N) (f : Module.End L M) (g : Module.End L N),
    (∀ (x : M), (c : M → N) ((f : M → M) x) = (g : N → N) ((c : M → N) x)) →
      ∀ (Q : Polynomial L) (x : M),
        (c : M → N) (((Polynomial.aeval f : Polynomial L → Module.End L M) Q : M → M) x) =
          ((Polynomial.aeval g : Polynomial L → Module.End L N) Q : N → N) ((c : M → N) x) := by sorry
