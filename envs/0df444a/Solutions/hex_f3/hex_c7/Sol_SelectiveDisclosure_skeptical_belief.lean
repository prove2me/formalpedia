-- Prove2me | solution 1 for SelectiveDisclosure.skeptical_belief
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:58.936573+00:00
-- url     : https://prove2.me/submissions/2d9b8cab-4c8f-4b90-908e-11d5a1a78790

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

/-! Skeptical beliefs: the worst belief supported on a set of states. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Skeptic

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem astar_ne [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => E.recvPayoff π a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩

theorem uLow_mem [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) :
    E.uLow π ∈ E.us '' E.Astar π :=
  ((Set.toFinite _).image _).isClosed.csInf_mem ((astar_ne E π).image _)
    ((Set.toFinite _).image _).bddBelow

theorem uLow_le_uBar [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : E.uLow π ≤ E.uBar π := by
  obtain ⟨a, ha⟩ := astar_ne E π
  exact (csInf_le ((Set.toFinite _).image _).bddBelow ⟨a, ha, rfl⟩).trans
    (le_csSup ((Set.toFinite _).image _).bddAbove ⟨a, ha, rfl⟩)

/-- **Skeptical belief.** For every nonempty set `S` of states there is a belief `μ` supported in
`S` whose worst-case sender payoff `u̲(μ)` is below `ū(μ')`, and below `u̲(μ')`, for every belief
`μ'` supported in `S`. -/
theorem skeptical_belief [Nonempty A] (E : Environment Θ A) (S : Set Θ) (hS : S.Nonempty) :
    ∃ μ ∈ stdSimplex ℝ Θ, (∀ θ, 0 < μ θ → θ ∈ S) ∧
      ∀ μ' ∈ stdSimplex ℝ Θ, (∀ θ, 0 < μ' θ → θ ∈ S) →
        E.uLow μ ≤ E.uLow μ' ∧ E.uLow μ ≤ E.uBar μ' := by
  classical
  set F := {μ : Θ → ℝ | μ ∈ stdSimplex ℝ Θ ∧ ∀ θ, 0 < μ θ → θ ∈ S}
  obtain ⟨θ0, hθ0⟩ := hS
  have hF : (Pi.single θ0 1 : Θ → ℝ) ∈ F := by
    refine ⟨⟨fun θ => ?_, by simp⟩, fun θ hθ => ?_⟩
    · by_cases h : θ = θ0 <;> simp [h]
    · by_cases h : θ = θ0
      · rw [h]; exact hθ0
      · simp [h] at hθ
  -- the set of attained values is finite
  have hfin : (E.uLow '' F).Finite :=
    (Set.finite_range E.us).subset (by
      rintro _ ⟨μ, -, rfl⟩
      obtain ⟨a, -, ha⟩ := uLow_mem E μ
      exact ⟨a, ha⟩)
  obtain ⟨v, ⟨μ, hμF, rfl⟩, hmin⟩ := Set.exists_min_image (E.uLow '' F) id hfin
    ⟨_, Set.mem_image_of_mem _ hF⟩
  refine ⟨μ, hμF.1, hμF.2, fun μ' hμ' hS' => ?_⟩
  have h1 : E.uLow μ ≤ E.uLow μ' := hmin _ (Set.mem_image_of_mem _ ⟨hμ', hS'⟩)
  exact ⟨h1, h1.trans (uLow_le_uBar E μ')⟩

end Skeptic

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (S : Set Θ) (hS : S.Nonempty) :
    ∃ μ ∈ stdSimplex ℝ Θ, (∀ θ, 0 < μ θ → θ ∈ S) ∧
      ∀ μ' ∈ stdSimplex ℝ Θ, (∀ θ, 0 < μ' θ → θ ∈ S) →
        E.uLow μ ≤ E.uLow μ' ∧ E.uLow μ ≤ E.uBar μ' :=
  Skeptic.skeptical_belief E S hS
