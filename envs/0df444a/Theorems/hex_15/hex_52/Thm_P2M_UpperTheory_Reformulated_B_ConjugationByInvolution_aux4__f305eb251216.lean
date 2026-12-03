-- Prove2me | Theorems.hex_15.hex_52.Thm_P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux4__f305eb251216
-- name    : P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux4__f305eb251216
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:27:44.523215+00:00
-- url     : https://prove2.me/theorems/155235a6-6cc4-5746-9d09-71538abcf4fc
-- title:
--   P2 M Upper Theory Reformulated B Conjugation By Involution aux4  f305eb251216: P2 M Upper Theory Reformulated B Conjugation By Involution aux4  f305eb251216
-- statement:
--   The P2 M Upper Theory Reformulated B Conjugation By Involution aux4  f305eb251216 construction uses the P2 M Upper Theory Reformulated B Conjugation By Involution aux4  f305eb251216 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L25-L29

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

theorem P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux4__f305eb251216.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g⁻¹ : Matrix n n R).transpose * (↑g : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«ConjugationByInvolution».«aux4».«» := P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux4__f305eb251216
