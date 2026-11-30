-- Prove2me | Theorems.hex_28.hex_52.Thm_UpperTheory_Reformulated_B_ExistsEvaluation_exists_eval
-- name    : UpperTheory.Reformulated.B.ExistsEvaluation.exists_eval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:10.183621+00:00
-- url     : https://prove2.me/theorems/28520157-e2ab-539e-8a2f-28ba3197bec9
-- title:
--   Exists Evaluation: exists eval
-- statement:
--   The Exists Evaluation construction uses the exists eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsEvaluation.lean#L3-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsEvaluation.lean#L3-L37

import Mathlib
import Definitions.hex_a3.hex_88.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ExistsEvaluation.exists_eval :
    ∀ {C Ω J : Type}
    [inst : CommRing C] [inst_1 : Field Ω] [Fintype J] (f : (J → C) →+* Ω),
    ∃ (j : J),
      ∀ (v : J → C), (f : (J → C) → Ω) v = (f : (J → C) → Ω) ((Algebra.algebraMap C (J → C) : C → J → C) (v j)) := by sorry
