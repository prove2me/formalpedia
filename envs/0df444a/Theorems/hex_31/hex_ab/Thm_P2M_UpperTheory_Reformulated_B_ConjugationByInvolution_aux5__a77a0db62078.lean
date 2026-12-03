-- Prove2me | Theorems.hex_31.hex_ab.Thm_P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux5__a77a0db62078
-- name    : P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux5__a77a0db62078
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:27:46.175177+00:00
-- url     : https://prove2.me/theorems/31ab0fbb-2862-5546-ae65-d08f58e0fe0e
-- title:
--   P2 M Upper Theory Reformulated B Conjugation By Involution aux5  a77a0db62078: P2 M Upper Theory Reformulated B Conjugation By Involution aux5  a77a0db62078
-- statement:
--   The P2 M Upper Theory Reformulated B Conjugation By Involution aux5  a77a0db62078 construction uses the P2 M Upper Theory Reformulated B Conjugation By Involution aux5  a77a0db62078 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L31-L35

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

theorem P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux5__a77a0db62078.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g : Matrix n n R).transpose * (↑g⁻¹ : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«ConjugationByInvolution».«aux5».«» := P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux5__a77a0db62078
