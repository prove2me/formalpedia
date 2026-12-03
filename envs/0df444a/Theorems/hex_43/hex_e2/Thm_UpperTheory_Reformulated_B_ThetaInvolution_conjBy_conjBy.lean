-- Prove2me | Theorems.hex_43.hex_e2.Thm_UpperTheory_Reformulated_B_ThetaInvolution_conjBy_conjBy
-- name    : UpperTheory.Reformulated.B.ThetaInvolution.conjBy_conjBy
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T20:28:19.597535+00:00
-- url     : https://prove2.me/theorems/43e2652a-6ae1-57d5-a89d-2c2afc09b37c
-- title:
--   Theta Involution: conj By conj By
-- statement:
--   The Theta Involution construction uses the conj By conj By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L154-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L154-L172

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

theorem UpperTheory.Reformulated.B.ThetaInvolution.conjBy_conjBy :
    ∀ {C D : Type} [inst : CommRing C] [inst_1 : Group D] (h h' : GL (Fin (3 : ℕ)) C)
      (r : D →* UpperTheory.Reformulated.B.ThetaInvolution.GG (3 : ℕ) C),
      UpperTheory.Reformulated.B.ThetaInvolution.conjBy (h * h')⁻¹ (UpperTheory.Reformulated.B.ThetaInvolution.conjBy h r) = UpperTheory.Reformulated.B.ThetaInvolution.conjBy h'⁻¹ r := by sorry
