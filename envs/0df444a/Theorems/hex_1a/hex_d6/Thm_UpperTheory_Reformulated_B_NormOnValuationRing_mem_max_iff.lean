-- Prove2me | Theorems.hex_1a.hex_d6.Thm_UpperTheory_Reformulated_B_NormOnValuationRing_mem_max_iff
-- name    : UpperTheory.Reformulated.B.NormOnValuationRing.mem_max_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:38.109988+00:00
-- url     : https://prove2.me/theorems/1ad6eb9f-eb82-4895-a04e-5c62d4ea84c9
-- title:
--   Norm On Valuation Ring: mem max iff
-- statement:
--   The Norm On Valuation Ring construction uses the mem max iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormOnValuationRing.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormOnValuationRing.lean#L23-L57

import Mathlib
import Definitions.hex_66.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormOnValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal

theorem UpperTheory.Reformulated.B.NormOnValuationRing.mem_max_iff :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {T : Type}
    [inst_1 : CommRing T] [inst_2 : IsLocalRing T] [inst_3 : Algebra ℤ_[l] T] [Algebra.IsIntegral ℤ_[l] T]
    (φ : T →ₐ[ℤ_[l]] PadicAlgCl l) (x : T), x ∈ IsLocalRing.maximalIdeal T ↔ ‖(φ : T → PadicAlgCl l) x‖ < (1 : ℝ) := by sorry
