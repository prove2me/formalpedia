-- Prove2me | Theorems.hex_33.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_SignActionTheta_aux4__da61a920a536
-- name    : P2M_UpperTheory_Reformulated_B_SignActionTheta_aux4__da61a920a536
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:15:50.762789+00:00
-- url     : https://prove2.me/theorems/33d01df3-7c49-50d7-8573-cd0cc9b5d819
-- title:
--   P2 M Upper Theory Reformulated B Sign Action Theta aux4  da61a920a536: P2 M Upper Theory Reformulated B Sign Action Theta aux4  da61a920a536
-- statement:
--   The P2 M Upper Theory Reformulated B Sign Action Theta aux4  da61a920a536 construction uses the P2 M Upper Theory Reformulated B Sign Action Theta aux4  da61a920a536 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L22-L26

import Mathlib
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_SignActionTheta_aux4__da61a920a536.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g⁻¹ : Matrix n n R).transpose * (↑g : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«SignActionTheta».«aux4».«» := P2M_UpperTheory_Reformulated_B_SignActionTheta_aux4__da61a920a536
