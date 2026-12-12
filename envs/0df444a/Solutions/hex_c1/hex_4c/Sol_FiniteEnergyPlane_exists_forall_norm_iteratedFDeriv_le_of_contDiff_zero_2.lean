-- Prove2me | solution 2 for FiniteEnergyPlane.exists_forall_norm_iteratedFDeriv_le_of_contDiff_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:04:08.288205+00:00
-- url     : https://prove2.me/submissions/9be86b29-75eb-4b07-a8a0-bd8ac170fa5b

import Mathlib
open Filter Topology
open scoped ContDiff
theorem solution {Λ E G : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Λ × E → G) (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ y, F (0, y) = 0) (K : Set E) (hK : IsCompact K) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ r > 0, ∀ p : Λ, ‖p‖ < r → ∀ m ≤ k, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => F (p, y)) y‖ ≤ η := by
  have key : ∀ (m : ℕ) (p : Λ) (y : E), iteratedFDeriv ℝ m (fun y => F (p, y)) y
      = (iteratedFDeriv ℝ m F (p, y)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ Λ E) := by
    intro m p y
    have e : (fun y => F (p, y)) = (fun z : Λ × E => F (z + (p, 0))) ∘ (ContinuousLinearMap.inr ℝ Λ E) := by
      ext y; simp
    have hf : ContDiff ℝ ∞ (fun z : Λ × E => F (z + (p, 0))) :=
      hF.comp (contDiff_id.add contDiff_const)
    rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inr ℝ Λ E)
      hf y (by exact_mod_cast le_top)]
    rw [iteratedFDeriv_comp_add_right]
    simp
  let ψ : ℕ → Λ × E → ℝ := fun m z => ‖iteratedFDeriv ℝ m (fun y => F (z.1, y)) z.2‖
  have hψ : ∀ m, Continuous (ψ m) := by
    intro m
    have hc : Continuous (fun z : Λ × E => iteratedFDeriv ℝ m F z) :=
      hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have : Continuous (fun z : Λ × E => (iteratedFDeriv ℝ m F z).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ Λ E)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => ContinuousLinearMap.inr ℝ Λ E)).continuous.comp hc
    have := this.norm
    simpa [ψ, key] using this
  have hz : ∀ m y, ψ m (0, y) = 0 := by
    intro m y
    have : (fun y => F ((0:Λ), y)) = fun _ => (0:G) := funext h0
    simp [ψ, this]
  let N : Set (Λ × E) := {z | ∀ m ∈ Finset.range (k+1), ψ m z < η}
  have hN : IsOpen N := by
    have : N = ⋂ m ∈ Finset.range (k+1), {z | ψ m z < η} := by ext; simp [N]
    rw [this]
    exact isOpen_biInter_finset fun m _ => isOpen_lt (hψ m) continuous_const
  have hsub : ({(0:Λ)} : Set Λ) ×ˢ K ⊆ N := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    simp at hp; subst hp
    intro m _; simpa [hz] using hη
  obtain ⟨u, v, hu, hv, hsu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hN hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu 0 (hsu rfl)
  refine ⟨r, hr, fun p hp m hm y hy => ?_⟩
  have hp' : p ∈ u := hball (by simpa using hp)
  have := huv (Set.mk_mem_prod hp' (hKv hy))
  exact (this m (Finset.mem_range.mpr (by omega))).le
