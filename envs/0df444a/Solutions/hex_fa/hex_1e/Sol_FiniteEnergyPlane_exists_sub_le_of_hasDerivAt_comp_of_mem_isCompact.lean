-- Prove2me | solution 1 for FiniteEnergyPlane.exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:42:06.684143+00:00
-- url     : https://prove2.me/submissions/7db16ff8-99cc-4b56-ac92-9a0cd49f92e6

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact



namespace FiniteEnergyPlane

open Set

/-- Let `K` be a compact set and `V, W : X → ℝ` continuous on `K` with `W > 0` on `K`. There is a
uniform bound `T` on the length of every time interval `[a, b]` during which a curve `γ` stays in
`K` while `V ∘ γ` has derivative `W ∘ γ`. -/
theorem exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact_aux {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {V W : X → ℝ} (hV : ContinuousOn V K)
    (hW : ContinuousOn W K) (hWpos : ∀ z ∈ K, 0 < W z) :
    ∃ T : ℝ, ∀ (γ : ℝ → X) (a b : ℝ), a ≤ b → (∀ t ∈ Icc a b, γ t ∈ K) →
      (∀ t ∈ Icc a b, HasDerivAt (fun s => V (γ s)) (W (γ t)) t) → b - a ≤ T := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨0, fun γ a b hab hγ _ => ?_⟩
    have := hγ a ⟨le_rfl, hab⟩
    rw [hKe] at this
    exact absurd this (Set.notMem_empty _)
  obtain ⟨z₁, hz₁K, hz₁⟩ := hK.exists_isMinOn hKne hW
  set c := W z₁ with hc
  have hcpos : 0 < c := hWpos z₁ hz₁K
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hV
  refine ⟨2 * M / c, fun γ a b hab hγ hd => ?_⟩
  -- `t ↦ V (γ t) - c t` is monotone on `[a, b]`.
  have hmono : MonotoneOn (fun t => V (γ t) - c * t) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun t => W (γ t) - c)
    · intro t ht
      have := (hd t ht).sub ((hasDerivAt_id t).const_mul c)
      exact this.continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc a b := interior_subset ht
      have := (hd t ht').sub ((hasDerivAt_id t).const_mul c)
      simp only [mul_one] at this
      exact this.hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Icc a b := interior_subset ht
      have := hz₁ (hγ t ht')
      simp only [mem_setOf_eq] at this
      linarith
  have h := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at h
  have hMa := hM (γ a) (hγ a ⟨le_rfl, hab⟩)
  have hMb := hM (γ b) (hγ b ⟨hab, le_rfl⟩)
  rw [Real.norm_eq_abs] at hMa hMb
  have h1 : c * (b - a) ≤ 2 * M := by
    have := abs_le.mp hMa
    have := abs_le.mp hMb
    nlinarith
  rw [le_div_iff₀ hcpos]
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set

theorem solution {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {V W : X → ℝ} (hV : ContinuousOn V K)
    (hW : ContinuousOn W K) (hWpos : ∀ z ∈ K, 0 < W z) :
    ∃ T : ℝ, ∀ (γ : ℝ → X) (a b : ℝ), a ≤ b → (∀ t ∈ Icc a b, γ t ∈ K) →
      (∀ t ∈ Icc a b, HasDerivAt (fun s => V (γ s)) (W (γ t)) t) → b - a ≤ T :=
  exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact_aux hK hV hW hWpos
