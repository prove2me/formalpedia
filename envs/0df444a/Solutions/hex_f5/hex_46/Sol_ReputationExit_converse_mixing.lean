-- Prove2me | solution 1 for ReputationExit.converse_mixing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:40:26.105259+00:00
-- url     : https://prove2.me/submissions/5d918e6a-464c-4ee7-a438-225fcdbff595

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false

namespace ReputationExit

/-- **Ingredients of the mixing equilibrium in the converse of Theorem 1** (pp. 32–33).
(1) If `β ∈ (0,1)` and the prior `p = μ₀(ω_R) ∈ (0,1]` satisfies `p > 1 - β`, there is a unique
`σ ∈ (0,1)` with `p σ + (1 - p) = β`: the rational type's probability on `c*` that makes the
short-run players' belief about the action equal to `β c*`.
(2) If `g` is continuous on a connected set `S` and takes a value `≤ 0` and a value `≥ 0` on `S`,
then `g(a) = 0` for some `a ∈ S`. -/
theorem converse_mixing_main :
    (∀ {p β : ℝ}, 0 < p → p ≤ 1 → 0 < β → β < 1 → 1 - β < p →
      ∃! σ : ℝ, σ ∈ Set.Ioo (0 : ℝ) 1 ∧ p * σ + (1 - p) = β) ∧
    (∀ {X : Type} [TopologicalSpace X] {S : Set X} {g : X → ℝ}, IsPreconnected S →
      ContinuousOn g S → ∀ αp ∈ S, ∀ αm ∈ S, g αp ≤ 0 → 0 ≤ g αm → ∃ a ∈ S, g a = 0) := by
  constructor
  · intro p β hp hp1 hβ0 hβ1 hpβ
    refine ⟨(β - (1 - p)) / p, ⟨⟨div_pos (by linarith) hp, ?_⟩, ?_⟩, ?_⟩
    · rw [div_lt_one hp]; linarith
    · field_simp; ring
    · rintro σ ⟨-, hσ⟩
      field_simp; linarith
  · intro X _ S g hS hg αp hαp αm hαm h1 h2
    obtain ⟨a, ha, hga⟩ := hS.intermediate_value hαp hαm hg ⟨h1, h2⟩
    exact ⟨a, ha, hga⟩

end ReputationExit

theorem solution :
    (∀ {p β : ℝ}, 0 < p → p ≤ 1 → 0 < β → β < 1 → 1 - β < p →
      ∃! σ : ℝ, σ ∈ Set.Ioo (0 : ℝ) 1 ∧ p * σ + (1 - p) = β) ∧
    (∀ {X : Type} [TopologicalSpace X] {S : Set X} {g : X → ℝ}, IsPreconnected S →
      ContinuousOn g S → ∀ αp ∈ S, ∀ αm ∈ S, g αp ≤ 0 → 0 ≤ g αm → ∃ a ∈ S, g a = 0) :=
  ReputationExit.converse_mixing_main
