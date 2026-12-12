-- Prove2me | solution 1 for FiniteEnergyPlane.exists_forall_norm_iteratedFDeriv_le_of_contDiff_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T10:59:37.679887+00:00
-- url     : https://prove2.me/submissions/536c35f2-9fe7-479f-b058-17dfb03918bd

import Mathlib

open Set Metric Filter Topology
open scoped ContDiff

/-! Parametric smallness: a jointly smooth family vanishing at the zero parameter is small in every
`C^k` norm on a compact set for small parameters. -/


namespace FiniteEnergyPlane

section
variable {Λ E G : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma pfc_contDiff_iteratedFDeriv_param (F : Λ × E → G) (hF : ContDiff ℝ ∞ F) (m : ℕ) :
    ContDiff ℝ ∞ (fun z : Λ × E => iteratedFDeriv ℝ m (fun y => F (z.1, y)) z.2) := by
  induction m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (LinearIsometryEquiv.contDiff (continuousMultilinearCurryFin0 ℝ E G).symm).comp hF
  | succ m ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have h := ContDiff.fderiv (𝕜 := ℝ) (f := fun (z : Λ × E) (y : E) =>
      iteratedFDeriv ℝ m (fun y => F (z.1, y)) y) (g := fun z : Λ × E => z.2) (m := ∞) (n := ∞)
      ?_ contDiff_snd (by simp)
    · exact (LinearIsometryEquiv.contDiff
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).symm).comp h
    · exact ih.comp (contDiff_fst.fst.prodMk contDiff_snd)

theorem pfc_main (F : Λ × E → G)
    (hF : ContDiff ℝ ∞ F) (h0 : ∀ y, F (0, y) = 0) (K : Set E) (hK : IsCompact K) (k : ℕ) (η : ℝ)
    (hη : 0 < η) :
    ∃ r > 0, ∀ p : Λ, ‖p‖ < r → ∀ m ≤ k, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => F (p, y)) y‖ ≤ η := by
  have hm : ∀ m : ℕ, ∀ᶠ p in 𝓝 (0 : Λ), ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => F (p, y)) y‖ < η := by
    intro m
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc := (pfc_contDiff_iteratedFDeriv_param F hF m).continuous.continuousAt (x := ((0 : Λ), y))
    have hz : iteratedFDeriv ℝ m (fun y => F ((0 : Λ), y)) y = 0 := by
      have : (fun y => F ((0 : Λ), y)) = fun _ => (0 : G) := funext h0
      rw [this, iteratedFDeriv_fun_zero]; rfl
    exact hc.norm.eventually (Iio_mem_nhds (by simpa [hz] using hη))
  have hall : ∀ᶠ p in 𝓝 (0 : Λ), ∀ m ∈ Finset.range (k + 1), ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => F (p, y)) y‖ < η :=
    (Finset.eventually_all _).2 fun m _ => hm m
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨r, hr, fun p hp m hmk y hy => (hball p ?_ m ?_ y hy).le⟩
  · simpa [mem_ball, dist_zero_right] using hp
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le hmk)

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

theorem solution {Λ E G : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Λ × E → G) (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ y, F (0, y) = 0) (K : Set E) (hK : IsCompact K) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ r > 0, ∀ p : Λ, ‖p‖ < r → ∀ m ≤ k, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => F (p, y)) y‖ ≤ η :=
  pfc_main F hF h0 K hK k η hη
