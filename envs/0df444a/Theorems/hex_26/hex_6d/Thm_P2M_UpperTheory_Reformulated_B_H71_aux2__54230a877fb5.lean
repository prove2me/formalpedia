-- Prove2me | Theorems.hex_26.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_H71_aux2__54230a877fb5
-- name    : P2M_UpperTheory_Reformulated_B_H71_aux2__54230a877fb5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:11.68288+00:00
-- url     : https://prove2.me/theorems/266d3b4a-66d5-50b0-8660-f306ef77bb89
-- title:
--   P2 M Upper Theory Reformulated B H71 aux2  54230a877fb5: P2 M Upper Theory Reformulated B H71 aux2  54230a877fb5
-- statement:
--   The P2 M Upper Theory Reformulated B H71 aux2  54230a877fb5 construction uses the P2 M Upper Theory Reformulated B H71 aux2  54230a877fb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapTor.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapTor.lean#L7-L14

import Mathlib
import Definitions.hex_94.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapTor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_H71_aux2__54230a877fb5.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (t : Rˣ),
      ((Matrix.diagonal fun (i : Fin (3 : ℕ)) ↦ (↑(t ^ UpperTheory.Reformulated.B.H71.wt1 i) : R)) *
          Matrix.diagonal fun (i : Fin (3 : ℕ)) ↦ (↑(t ^ UpperTheory.Reformulated.B.H71.wt1 i)⁻¹ : R)) =
        (1 : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) R) := by sorry

alias «UpperTheory».«Reformulated».«B».«H71».«aux2».«» := P2M_UpperTheory_Reformulated_B_H71_aux2__54230a877fb5
