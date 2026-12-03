-- Prove2me | Theorems.hex_02.hex_43.Thm_P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux11__0c3940c41e2b
-- name    : P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux11__0c3940c41e2b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T20:28:19.486267+00:00
-- url     : https://prove2.me/theorems/02439157-76c3-5681-ac88-499deae1da7a
-- title:
--   P2 M Upper Theory Reformulated B Theta Involution aux11  0c3940c41e2b: P2 M Upper Theory Reformulated B Theta Involution aux11  0c3940c41e2b
-- statement:
--   The P2 M Upper Theory Reformulated B Theta Involution aux11  0c3940c41e2b construction uses the P2 M Upper Theory Reformulated B Theta Involution aux11  0c3940c41e2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L105-L110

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

theorem P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux11__0c3940c41e2b.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R],
      (if (1 : ℤˣ) = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R) =
        (1 : MulAut (GL (Fin m) R)) := by sorry

alias «UpperTheory».«Reformulated».«B».«ThetaInvolution».«aux11».«» := P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux11__0c3940c41e2b
