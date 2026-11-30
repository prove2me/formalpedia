-- Prove2me | Theorems.hex_30.hex_07.Thm_UpperTheory_isOpen_stabilizer_linear_map
-- name    : UpperTheory.isOpen_stabilizer_linear_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:47.596871+00:00
-- url     : https://prove2.me/theorems/3007246a-c65e-4509-a433-509b9ee6428f
-- title:
--   Upper Theory: is Open stabilizer linear map
-- statement:
--   The Upper Theory construction uses the is Open stabilizer linear map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsOpenStabilizerLinearMap.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsOpenStabilizerLinearMap.lean#L3-L16

import Mathlib
import Definitions.hex_0d.hex_38.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsOpenStabilizerLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.isOpen_stabilizer_linear_map :
    ∀ {G V M : Type} [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup M] [Module ℂ M] (R : G → M →ₗ[ℂ] M) (f : V →ₗ[ℂ] M), (∀ v : V, IsOpen {g : G | R g (f v) = f v}) → IsOpen {g : G | R g ∘ₗ f = f} := by sorry
