-- Prove2me | Theorems.hex_21.hex_42.Thm_P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux9__43d28b31363b
-- name    : P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux9__43d28b31363b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:27:45.869937+00:00
-- url     : https://prove2.me/theorems/2142a72e-1e4f-5417-92e3-159b058d60ba
-- title:
--   P2 M Upper Theory Reformulated B Conjugation By Involution aux9  43d28b31363b: P2 M Upper Theory Reformulated B Conjugation By Involution aux9  43d28b31363b
-- statement:
--   The P2 M Upper Theory Reformulated B Conjugation By Involution aux9  43d28b31363b construction uses the P2 M Upper Theory Reformulated B Conjugation By Involution aux9  43d28b31363b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L81-L88

import Mathlib
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux9__43d28b31363b.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g h : GL (Fin m) R),
      UpperTheory.Reformulated.B.ConjugationByInvolution.theta (g * h) = UpperTheory.Reformulated.B.ConjugationByInvolution.theta g * UpperTheory.Reformulated.B.ConjugationByInvolution.theta h := by sorry

alias «UpperTheory».«Reformulated».«B».«ConjugationByInvolution».«aux9».«» := P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux9__43d28b31363b
