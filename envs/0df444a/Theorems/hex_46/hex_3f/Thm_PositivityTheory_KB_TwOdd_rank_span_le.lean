-- Prove2me | Theorems.hex_46.hex_3f.Thm_PositivityTheory_KB_TwOdd_rank_span_le
-- name    : PositivityTheory.KB.TwOdd.rank_span_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:11.308359+00:00
-- url     : https://prove2.me/theorems/463f14cd-6d99-4f94-91af-248f81a7bb7b
-- title:
--   Tw Odd: rank span le
-- statement:
--   The Tw Odd construction uses the rank span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddSpanRank/RankSpanLe.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddSpanRank/RankSpanLe.lean#L7-L45

import Mathlib
import Definitions.hex_e2.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddSpanRank_RankSpanLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwOdd

theorem PositivityTheory.KB.TwOdd.rank_span_le {A : Type} [AddCommGroup A] [inst : Module ℤ A] (S : Set A) {ι C : Type} [Fintype ι] [AddCommGroup C]
    [Module ℝ C] (θ : C →ₗ[ℝ] ℝ ⊗[ℤ] A) (T : C →ₗ[ℝ] (ι → ℝ)) (h0 : ∀ z, T z = 0 → θ z = 0)
    (hS : ∀ s ∈ S, ∃ z, θ z = (1 : ℝ) ⊗ₜ s) :
    Module.rank ℤ (Submodule.span ℤ S) ≤ Fintype.card ι := by sorry
