-- Prove2me | Theorems.hex_2c.hex_d0.Thm_UpperTheory_isOpen_stabilizer_add_smul
-- name    : UpperTheory.isOpen_stabilizer_add_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:36.351034+00:00
-- url     : https://prove2.me/theorems/2cd070db-aa4f-5674-9ec8-90daffd1c3a5
-- title:
--   Upper Theory: is Open stabilizer add smul
-- statement:
--   The Upper Theory construction uses the is Open stabilizer add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsOpenStabilizerAddSmul.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsOpenStabilizerAddSmul.lean#L3-L23

import Mathlib
import Definitions.hex_6e.hex_51.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsOpenStabilizerAddSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.isOpen_stabilizer_add_smul :
    ∀ {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ G V) (a b : V) (z : ℂ),
        IsOpen {g : G | ρ g a = a} → IsOpen {g : G | ρ g b = b} → IsOpen {g : G | ρ g (a + z • b) = a + z • b} := by sorry
