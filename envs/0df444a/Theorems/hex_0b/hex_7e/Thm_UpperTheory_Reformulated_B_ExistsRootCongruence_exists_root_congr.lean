-- Prove2me | Theorems.hex_0b.hex_7e.Thm_UpperTheory_Reformulated_B_ExistsRootCongruence_exists_root_congr
-- name    : UpperTheory.Reformulated.B.ExistsRootCongruence.exists_root_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:26.597118+00:00
-- url     : https://prove2.me/theorems/0b7e276a-1f3a-4556-b335-90c3c9c0b0b4
-- title:
--   Exists Root Congruence: exists root congr
-- statement:
--   The Exists Root Congruence construction uses the exists root congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsRootCongruence.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsRootCongruence.lean#L75-L92

import Mathlib
import Definitions.hex_7c.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRootCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem UpperTheory.Reformulated.B.ExistsRootCongruence.exists_root_congr :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {x : PadicAlgCl l},
    ‖x‖ = (1 : ℝ) → ∃ (m : ℕ) (ζ : PadicAlgCl l), ¬l ∣ m ∧ ζ ^ m = (1 : PadicAlgCl l) ∧ ‖x - ζ‖ < (1 : ℝ) := by sorry
