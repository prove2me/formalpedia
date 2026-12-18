-- Prove2me | solution 1 for SelectiveDisclosure.bridging_belief
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:21:04.540158+00:00
-- url     : https://prove2.me/submissions/a82cba2f-6ece-4b8a-8e17-bc216ec657d6

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

/-! Bridging beliefs: along a segment of beliefs, the interval `[u̲, ū]` of sender payoffs from
receiver best replies sweeps every intermediate value. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Bridge

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem astar_ne [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => E.recvPayoff π a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩

theorem uLow_le_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    E.uLow π ≤ c ↔ ∃ a ∈ E.Astar π, E.us a ≤ c := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := ((Set.toFinite _).image _).isClosed.csInf_mem
      ((astar_ne E π).image E.us) ((Set.toFinite _).image _).bddBelow
    exact ⟨a, ha, by unfold Environment.uLow at h; rw [he]; exact h⟩
  · rintro ⟨a, ha, hc⟩
    exact (csInf_le ((Set.toFinite _).image _).bddBelow ⟨a, ha, rfl⟩).trans hc

theorem le_uBar_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    c ≤ E.uBar π ↔ ∃ a ∈ E.Astar π, c ≤ E.us a := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := ((Set.toFinite _).image _).isClosed.csSup_mem
      ((astar_ne E π).image E.us) ((Set.toFinite _).image _).bddAbove
    exact ⟨a, ha, by unfold Environment.uBar at h; rw [he]; exact h⟩
  · rintro ⟨a, ha, hc⟩
    exact hc.trans (le_csSup ((Set.toFinite _).image _).bddAbove ⟨a, ha, rfl⟩)

theorem uLow_le_uBar [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : E.uLow π ≤ E.uBar π := by
  obtain ⟨a, ha⟩ := astar_ne E π
  exact (csInf_le ((Set.toFinite _).image _).bddBelow ⟨a, ha, rfl⟩).trans
    (le_csSup ((Set.toFinite _).image _).bddAbove ⟨a, ha, rfl⟩)

theorem continuous_recvPayoff (E : Environment Θ A) (a : A) :
    Continuous fun π : Θ → ℝ => E.recvPayoff π a := by
  unfold Environment.recvPayoff
  exact continuous_finsetSum _ fun θ _ => (continuous_apply θ).mul continuous_const

theorem isClosed_astar (E : Environment Θ A) (a : A) :
    IsClosed {π : Θ → ℝ | a ∈ E.Astar π} := by
  have : {π : Θ → ℝ | a ∈ E.Astar π} =
      ⋂ a', {π : Θ → ℝ | E.recvPayoff π a' ≤ E.recvPayoff π a} := by
    ext π; simp [Environment.Astar]
  rw [this]
  exact isClosed_iInter fun a' => isClosed_le (continuous_recvPayoff E a')
    (continuous_recvPayoff E a)

theorem isClosed_uLow_le [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Θ → ℝ | E.uLow π ≤ c} := by
  have : {π : Θ → ℝ | E.uLow π ≤ c} =
      ⋃ a ∈ (Finset.univ.filter fun a => E.us a ≤ c), {π : Θ → ℝ | a ∈ E.Astar π} := by
    ext π
    simp only [Set.mem_setOf_eq, uLow_le_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a

theorem isClosed_le_uBar [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Θ → ℝ | c ≤ E.uBar π} := by
  have : {π : Θ → ℝ | c ≤ E.uBar π} =
      ⋃ a ∈ (Finset.univ.filter fun a => c ≤ E.us a), {π : Θ → ℝ | a ∈ E.Astar π} := by
    ext π
    simp only [Set.mem_setOf_eq, le_uBar_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a

/-- **Bridging belief.** If the worst best-reply payoff at `μ₁` is at most `v` and the best
best-reply payoff at `μ₂` is at least `v`, some belief on the segment `[μ₁, μ₂]` has
`u̲(μ) ≤ v ≤ ū(μ)`. -/
theorem bridge [Nonempty A] (E : Environment Θ A) (μ₁ μ₂ : Θ → ℝ) (v : ℝ)
    (h₁ : E.uLow μ₁ ≤ v) (h₂ : v ≤ E.uBar μ₂) :
    ∃ μ ∈ segment ℝ μ₁ μ₂, E.uLow μ ≤ v ∧ v ≤ E.uBar μ := by
  set f : ℝ → (Θ → ℝ) := fun l => (1 - l) • μ₁ + l • μ₂ with hf
  have hfc : Continuous f := by
    rw [hf]; fun_prop
  set L := {l : ℝ | E.uLow (f l) ≤ v}
  set U := {l : ℝ | v ≤ E.uBar (f l)}
  have hL : IsClosed L := (isClosed_uLow_le E v).preimage hfc
  have hU : IsClosed U := (isClosed_le_uBar E v).preimage hfc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ L ∪ U := by
    intro l _
    by_cases h : E.uLow (f l) ≤ v
    · exact Or.inl h
    · exact Or.inr ((not_le.1 h).le.trans (uLow_le_uBar E _))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ L :=
    ⟨⟨le_refl _, zero_le_one⟩, by
      show E.uLow (f 0) ≤ v
      simp only [hf, sub_zero, one_smul, zero_smul, add_zero]; exact h₁⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U :=
    ⟨⟨zero_le_one, le_refl _⟩, by
      show v ≤ E.uBar (f 1)
      simp only [hf, sub_self, zero_smul, one_smul, zero_add]; exact h₂⟩
  obtain ⟨l, hl, hlL, hlU⟩ :=
    (isPreconnected_closed_iff.1 isPreconnected_Icc) L U hL hU hcov ⟨0, h0⟩ ⟨1, h1⟩
  refine ⟨f l, ⟨1 - l, l, by linarith [hl.2], hl.1, by ring, rfl⟩, hlL, hlU⟩

end Bridge

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (μ₁ μ₂ : Θ → ℝ) (v : ℝ)
    (h₁ : E.uLow μ₁ ≤ v) (h₂ : v ≤ E.uBar μ₂) :
    ∃ μ ∈ segment ℝ μ₁ μ₂, E.uLow μ ≤ v ∧ v ≤ E.uBar μ :=
  SelectiveDisclosure.Bridge.bridge E μ₁ μ₂ v h₁ h₂
