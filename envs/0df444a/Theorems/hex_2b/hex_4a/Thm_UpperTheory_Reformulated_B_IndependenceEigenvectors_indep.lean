-- Prove2me | Theorems.hex_2b.hex_4a.Thm_UpperTheory_Reformulated_B_IndependenceEigenvectors_indep
-- name    : UpperTheory.Reformulated.B.IndependenceEigenvectors.indep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:39.387402+00:00
-- url     : https://prove2.me/theorems/2b4a9a35-f46d-4354-ba2a-ca5b6bc62a37
-- title:
--   Independence Eigenvectors: indep
-- statement:
--   The Independence Eigenvectors construction uses the indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IndependenceEigenvectors.lean#L3-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IndependenceEigenvectors.lean#L3-L38

import Mathlib
import Definitions.hex_16.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IndependenceEigenvectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IndependenceEigenvectors.indep :
    ∀ {V I J : Type} [inst : AddCommGroup V]
    [inst_1 : _root_.Module ℂ V] (T : I → Module.End ℂ V) (v : J → V) (lam : J → I → ℂ),
    (∀ (j : J), v j ≠ (0 : V)) →
      (∀ (j : J) (i : I), (T i : V → V) (v j) = lam j i • v j) → Function.Injective lam → LinearIndependent ℂ v := by sorry
