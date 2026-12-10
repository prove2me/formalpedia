-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_comp
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:30:00.419906+00:00
-- url     : https://prove2.me/submissions/870c439e-17a1-47b4-ba08-06b9c9df891d

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem exists_bound_iteratedFDerivWithin_comp_aux {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (m : ℕ) (M₁ M₂ : ℝ) :
    ∃ M : ℝ, ∀ (g : Y → Z) (f : X → Y) (s : Set X) (t : Set Y), UniqueDiffOn ℝ s →
      UniqueDiffOn ℝ t → ContDiffOn ℝ m g t → ContDiffOn ℝ m f s → Set.MapsTo f s t → ∀ x ∈ s,
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ M₁) →
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ M₂) →
      ‖iteratedFDerivWithin ℝ m (fun y => g (f y)) s x‖ ≤ M := by
  refine ⟨(m.factorial : ℝ) * M₁ * (max 1 M₂) ^ m, ?_⟩
  intro g f s t hs ht hg hf hst x hx h1 h2
  exact norm_iteratedFDerivWithin_comp_le hg hf le_rfl ht hs hst hx h1 fun i hi him =>
    (h2 i him).trans ((le_max_right _ _).trans
      (le_self_pow₀ (le_max_left _ _) (Nat.one_le_iff_ne_zero.1 hi)))

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (m : ℕ) (M₁ M₂ : ℝ) :
    ∃ M : ℝ, ∀ (g : Y → Z) (f : X → Y) (s : Set X) (t : Set Y), UniqueDiffOn ℝ s →
      UniqueDiffOn ℝ t → ContDiffOn ℝ m g t → ContDiffOn ℝ m f s → Set.MapsTo f s t → ∀ x ∈ s,
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ M₁) →
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ M₂) →
      ‖iteratedFDerivWithin ℝ m (fun y => g (f y)) s x‖ ≤ M :=
  exists_bound_iteratedFDerivWithin_comp_aux m M₁ M₂
