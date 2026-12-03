-- Prove2me | Theorems.hex_2c.hex_4b.Thm_P2M_UpperTheory_Reformulated_B_SignActionTheta_aux5__2969589ac139
-- name    : P2M_UpperTheory_Reformulated_B_SignActionTheta_aux5__2969589ac139
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:15:49.700151+00:00
-- url     : https://prove2.me/theorems/2c4b6d98-0141-5270-9294-b76d48240fb0
-- title:
--   P2 M Upper Theory Reformulated B Sign Action Theta aux5  2969589ac139: P2 M Upper Theory Reformulated B Sign Action Theta aux5  2969589ac139
-- statement:
--   The P2 M Upper Theory Reformulated B Sign Action Theta aux5  2969589ac139 construction uses the P2 M Upper Theory Reformulated B Sign Action Theta aux5  2969589ac139 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L28-L32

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

theorem P2M_UpperTheory_Reformulated_B_SignActionTheta_aux5__2969589ac139.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g : Matrix n n R).transpose * (↑g⁻¹ : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«SignActionTheta».«aux5».«» := P2M_UpperTheory_Reformulated_B_SignActionTheta_aux5__2969589ac139
