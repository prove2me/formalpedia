-- Prove2me | Theorems.hex_34.hex_c6.Thm_GlobalTheory_T_schwartz_tendsto_of_pointwise_uniform_bounds
-- name    : GlobalTheory.T.schwartz_tendsto_of_pointwise_uniform_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:45.427268+00:00
-- url     : https://prove2.me/theorems/34c6c4f1-2e5f-4f90-8539-156f2168d2cd
-- title:
--   T: schwartz tendsto of pointwise uniform bounds
-- statement:
--   The T construction uses the schwartz tendsto of pointwise uniform bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTendstoOfPointwiseUniformBoundsStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTendstoOfPointwiseUniformBoundsStatement.lean#L7-L12

import Mathlib
import Definitions.hex_0b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTendstoOfPointwiseUniformBounds
import Mathlib
import Definitions.hex_27.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTendstoOfPointwiseUniformBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_tendsto_of_pointwise_uniform_bounds : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (F : ℕ → SchwartzMap V ℂ) (F0 : SchwartzMap V ℂ),
    (∀ v, Tendsto (fun m => F m v) atTop (𝓝 (F0 v))) →
    (∀ k n : ℕ, ∃ C : ℝ, ∀ m v, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (F m) v‖ ≤ C) →
    Tendsto F atTop (𝓝 F0) := by sorry
