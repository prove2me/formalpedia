-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_extremized_pool_iff_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:35:30.56865+00:00
-- url     : https://prove2.me/submissions/dfdb986d-873e-4438-b811-16db71396309

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_a9.hex_a0.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool_all
import Theorems.hex_02.hex_60.Thm_PriorAgnosticAgg_RegGen_extremized_pool_iff

universe u

namespace PriorAgnosticAgg

/-- **Complete classification of extremized pools.** For every exponent `k ≥ 0`, the aggregator
`A^k / (A^k + (1-A)^k)` with `A = (x₁+x₂)/2` is general-minimax iff `k ≤ 2`. -/
theorem RegGen_extremized_pool_iff_all_aux :
    ∀ k : ℝ, 0 ≤ k →
      (RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by
  intro k k0
  rcases le_total k (1 / 5) with h | h
  · exact ⟨fun _ => by linarith, fun _ => RegGen_antiextremized_pool_all.{u} k k0 (by linarith)⟩
  · exact RegGen_extremized_pool_iff.{u} k h

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ k : ℝ, 0 ≤ k →
      (RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) :=
  RegGen_extremized_pool_iff_all_aux.{u}
