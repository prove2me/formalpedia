-- Prove2me | Theorems.hex_22.hex_fa.Thm_UpperTheory_Reformulated_B_Qf25_trace_zero
-- name    : UpperTheory.Reformulated.B.Qf25.trace_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:30.130914+00:00
-- url     : https://prove2.me/theorems/22fa053e-9a72-575f-bd84-c616ad17d048
-- title:
--   Qf25: trace zero
-- statement:
--   The Qf25 construction uses the trace zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TraceZero.lean#L8-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TraceZero.lean#L8-L88

import Mathlib
import Definitions.hex_92.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TraceZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] UpperTheory.Reformulated.B.Qf25.modFun

theorem UpperTheory.Reformulated.B.Qf25.trace_zero :
    ∀ {k : Type} [inst : Field k] (S T : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) k),
      T.det ≠ (0 : k) →
        S.charpoly.Separable →
          ∀ (v : Fin (2 : ℕ) → k),
            v ≠ (0 : Fin (2 : ℕ) → k) →
              T.mulVec v ∉ k ∙ v →
                ∀ (a b c : k),
                  S.mulVec v = a • v →
                    S.mulVec (T.mulVec v) = b • T.mulVec v →
                      S.mulVec (T.mulVec (T.mulVec v)) = c • T.mulVec (T.mulVec v) → T.trace = (0 : k) := by sorry
