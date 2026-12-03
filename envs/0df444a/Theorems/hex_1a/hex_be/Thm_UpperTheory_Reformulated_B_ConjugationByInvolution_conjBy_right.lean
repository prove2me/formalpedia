-- Prove2me | Theorems.hex_1a.hex_be.Thm_UpperTheory_Reformulated_B_ConjugationByInvolution_conjBy_right
-- name    : UpperTheory.Reformulated.B.ConjugationByInvolution.conjBy_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:27:45.028334+00:00
-- url     : https://prove2.me/theorems/1abef1fb-3aac-591f-a746-cfba5d1c28fd
-- title:
--   Conjugation By Involution: conj By right
-- statement:
--   The Conjugation By Involution construction uses the conj By right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L140-L147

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

theorem UpperTheory.Reformulated.B.ConjugationByInvolution.conjBy_right :
    ∀ {G R : Type} [inst : Group G] [inst_1 : CommRing R] {m : ℕ} (h : GL (Fin m) R) (r : G →* UpperTheory.Reformulated.B.ConjugationByInvolution.GG m R)
      (g : G),
      ((UpperTheory.Reformulated.B.ConjugationByInvolution.conjBy h r : G → UpperTheory.Reformulated.B.ConjugationByInvolution.GG m R) g).right = ((r : G → UpperTheory.Reformulated.B.ConjugationByInvolution.GG m R) g).right := by sorry
