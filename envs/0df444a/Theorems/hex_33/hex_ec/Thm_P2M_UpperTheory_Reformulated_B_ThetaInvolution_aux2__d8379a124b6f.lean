-- Prove2me | Theorems.hex_33.hex_ec.Thm_P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f
-- name    : P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T20:28:33.44471+00:00
-- url     : https://prove2.me/theorems/33ec5384-002c-4901-ad25-830341f92a38
-- title:
--   P2 M Upper Theory Reformulated B Theta Involution aux2  d8379a124b6f: P2 M Upper Theory Reformulated B Theta Involution aux2  d8379a124b6f
-- statement:
--   The P2 M Upper Theory Reformulated B Theta Involution aux2  d8379a124b6f construction uses the P2 M Upper Theory Reformulated B Theta Involution aux2  d8379a124b6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L7-L19

import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.ThetaInvolution.Jmat R m * UpperTheory.Reformulated.B.ThetaInvolution.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by sorry

alias «UpperTheory».«Reformulated».«B».«ThetaInvolution».«aux2».«» := P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f
