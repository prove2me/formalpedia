-- Prove2me | Theorems.hex_1f.hex_2c.Thm_UpperTheory_Reformulated_B_AdjoinForm_adjoin_form
-- name    : UpperTheory.Reformulated.B.AdjoinForm.adjoin_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:24.201727+00:00
-- url     : https://prove2.me/theorems/1f2cd69b-8568-4d1d-bef0-7042b273eb3e
-- title:
--   Adjoin Form: adjoin form
-- statement:
--   The Adjoin Form construction uses the adjoin form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AdjoinForm.lean#L5-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AdjoinForm.lean#L5-L26

import Mathlib
import Definitions.hex_b5.hex_53.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AdjoinForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField TensorProduct Matrix Pointwise NumberField Topology ContDiff NNReal ENNReal Polynomial DirectSum BigOperators InnerProductSpace Manifold

theorem UpperTheory.Reformulated.B.AdjoinForm.adjoin_form :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E]
    {d : ℕ},
    (0 : ℕ) < d → ∀ {x : E}, x ^ (2 : ℕ) = -(↑d : E) → ∀ y ∈ ℚ⟮x⟯, ∃ (s : ℚ) (t : ℚ), y = (↑s : E) + (↑t : E) * x := by sorry
