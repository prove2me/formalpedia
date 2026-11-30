-- Prove2me | Theorems.hex_38.hex_41.Thm_UpperTheory_Reformulated_B_Qj4_tmul_surjective_rank_one
-- name    : UpperTheory.Reformulated.B.Qj4.tmul_surjective_rank_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:45.106917+00:00
-- url     : https://prove2.me/theorems/3841c330-55d8-4eaa-aa14-c02e8688f225
-- title:
--   Qj4: tmul surjective rank one
-- statement:
--   The Qj4 construction uses the tmul surjective rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TmulSurjectiveRankOne.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TmulSurjectiveRankOne.lean#L3-L16

import Mathlib
import Definitions.hex_6a.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TmulSurjectiveRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qj4.tmul_surjective_rank_one :
    ∀ {O T X : Type} [inst : CommRing O]
    [inst_1 : AddCommGroup T] [inst_2 : _root_.Module O T] [inst_3 : AddCommGroup X] [inst_4 : _root_.Module O X]
    (x₀ : X), (∀ (x : X), ∃ (c : O), x = c • x₀) → ∀ (m : TensorProduct O T X), ∃ (t : T), t ⊗ₜ[O] x₀ = m := by sorry
