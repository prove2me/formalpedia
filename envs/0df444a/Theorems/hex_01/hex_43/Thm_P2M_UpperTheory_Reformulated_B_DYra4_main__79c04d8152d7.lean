-- Prove2me | Theorems.hex_01.hex_43.Thm_P2M_UpperTheory_Reformulated_B_DYra4_main__79c04d8152d7
-- name    : P2M_UpperTheory_Reformulated_B_DYra4_main__79c04d8152d7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:24.965046+00:00
-- url     : https://prove2.me/theorems/0143c865-e3fb-59cf-aa91-485599d59fe6
-- title:
--   P2 M Upper Theory Reformulated B DYra4 main  79c04d8152d7: P2 M Upper Theory Reformulated B DYra4 main  79c04d8152d7
-- statement:
--   The P2 M Upper Theory Reformulated B DYra4 main  79c04d8152d7 construction uses the P2 M Upper Theory Reformulated B DYra4 main  79c04d8152d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsBisTail.lean#L5-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsBisTail.lean#L5-L16

import Mathlib
import Definitions.hex_82.hex_1e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory

theorem P2M_UpperTheory_Reformulated_B_DYra4_main__79c04d8152d7.{u} :
    ∀ (S : ℕ → Type u) [∀ (a : ℕ), Finite (S a)] [∀ (a : ℕ), Nonempty (S a)] (t : (a : ℕ) → S (a + (1 : ℕ)) → S a),
      ∃ (s : (a : ℕ) → S a), ∀ (a : ℕ), t a (s (a + (1 : ℕ))) = s a := by sorry

alias «UpperTheory».«Reformulated».«B».«DYra4».«main».«» := P2M_UpperTheory_Reformulated_B_DYra4_main__79c04d8152d7
