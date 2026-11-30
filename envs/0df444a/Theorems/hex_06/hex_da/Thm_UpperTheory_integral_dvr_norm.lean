-- Prove2me | Theorems.hex_06.hex_da.Thm_UpperTheory_integral_dvr_norm
-- name    : UpperTheory.integral_dvr_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:32.741846+00:00
-- url     : https://prove2.me/theorems/06dae3f0-d814-5b35-919f-2a4efc8d488e
-- title:
--   Upper Theory: integral dvr norm
-- statement:
--   The Upper Theory construction uses the integral dvr norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsUnitOfInvIntegral.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsUnitOfInvIntegral.lean#L49-L64

import Mathlib
import Definitions.hex_64.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsUnitOfInvIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem UpperTheory.integral_dvr_norm :
    ∀ (l : ℕ) [Fact l.Prime] (O : Subalgebra ℤ_[l] (PadicAlgCl l)) [IsDiscreteValuationRing O]
        [Module.Finite ℤ_[l] O],
        (∀ x : PadicAlgCl l, ‖x‖ ≤ 1 → IsIntegral O x) ∧ (∀ a : O, ‖(a : PadicAlgCl l)‖ ≤ 1) ∧
          ∀ a : O, ¬ IsUnit a → ‖(a : PadicAlgCl l)‖ < 1 := by sorry
