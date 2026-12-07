-- Prove2me | solution 1 for FiniteEnergyPlane.exists_slice_C1_close
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T12:39:02.543461+00:00
-- url     : https://prove2.me/submissions/5c2baa23-9291-420b-8f21-e9019f8c6663

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.NormedSpace



namespace FiniteEnergyPlane

open Metric

theorem exists_slice_C1_close_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (Φ : ℝ × ℂ → E) (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Ioo (-ε) ε) (η : ℝ) (hη : 0 < η) :
    ∃ σ > 0, ∀ τ ∈ Set.Ioo (-ε) ε, |τ - τ₀| < σ → ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Φ (τ, z) - Φ (τ₀, z)‖ ≤ η ∧
      ‖fderivWithin ℝ (fun w => Φ (τ, w)) (closedBall 0 1) z -
        fderivWithin ℝ (fun w => Φ (τ₀, w)) (closedBall 0 1) z‖ ≤ η := by
  set S := Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1 with hS
  have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩
  have hUS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ioo (-ε) ε).prod hU
  have hcont : ContinuousOn Φ S := hΦ.continuousOn
  have hcd : ContinuousOn (fderivWithin ℝ Φ S) S := hΦ.continuousOn_fderivWithin hUS le_rfl
  obtain ⟨h1τ, h2τ⟩ := hτ₀
  set b := min (ε - τ₀) (τ₀ + ε) / 2 with hb_def
  have hb : 0 < b := div_pos (lt_min (by linarith) (by linarith)) two_pos
  have hb1 : b < ε - τ₀ := by
    have := min_le_left (ε - τ₀) (τ₀ + ε)
    have : 0 < min (ε - τ₀) (τ₀ + ε) := lt_min (by linarith) (by linarith)
    rw [hb_def]; linarith
  have hb2 : b < τ₀ + ε := by
    have := min_le_right (ε - τ₀) (τ₀ + ε)
    have : 0 < min (ε - τ₀) (τ₀ + ε) := lt_min (by linarith) (by linarith)
    rw [hb_def]; linarith
  set K := Set.Icc (τ₀ - b) (τ₀ + b) ×ˢ closedBall (0 : ℂ) 1 with hK_def
  have hKS : K ⊆ S := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hw⟩
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 1)
  obtain ⟨σ1, hσ1, h1⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hcont.mono hKS)) η hη
  obtain ⟨σ2, hσ2, h2⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hcd.mono hKS)) η hη
  have hslice : ∀ t ∈ Set.Ioo (-ε) ε, ∀ z ∈ closedBall (0 : ℂ) 1,
      fderivWithin ℝ (fun w => Φ (t, w)) (closedBall 0 1) z =
        (fderivWithin ℝ Φ S (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := by
    intro t ht z hz
    have hd : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S (t, z)) S (t, z) :=
      ((hΦ.differentiableOn one_ne_zero) (t, z) ⟨ht, hz⟩).hasFDerivWithinAt
    have hi : HasFDerivWithinAt (fun w : ℂ => (t, w)) (ContinuousLinearMap.inr ℝ ℝ ℂ)
        (closedBall 0 1) z := (hasFDerivAt_prodMk_right t z).hasFDerivWithinAt
    exact (hd.comp z hi (fun w hw => ⟨ht, hw⟩)).fderivWithin (hU z hz)
  refine ⟨min (min σ1 σ2) b, lt_min (lt_min hσ1 hσ2) hb, fun τ hτ hτσ z hz => ?_⟩
  have hτb : |τ - τ₀| < b := lt_of_lt_of_le hτσ (min_le_right _ _)
  rw [abs_lt] at hτb
  have hτK : (τ, z) ∈ K := ⟨⟨by linarith [hτb.1], by linarith [hτb.2]⟩, hz⟩
  have hτ₀K : (τ₀, z) ∈ K := ⟨⟨by linarith, by linarith⟩, hz⟩
  have hd : dist (τ, z) (τ₀, z) = |τ - τ₀| := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_eq_left (abs_nonneg _)
  constructor
  · have := h1 _ hτK _ hτ₀K (by
      rw [hd]; exact lt_of_lt_of_le hτσ (le_trans (min_le_left _ _) (min_le_left _ _)))
    rw [dist_eq_norm] at this
    exact this.le
  · rw [hslice τ hτ z hz, hslice τ₀ ⟨h1τ, h2τ⟩ z hz, ← ContinuousLinearMap.sub_comp]
    have := h2 _ hτK _ hτ₀K (by
      rw [hd]; exact lt_of_lt_of_le hτσ (le_trans (min_le_left _ _) (min_le_right _ _)))
    rw [dist_eq_norm] at this
    calc _ ≤ ‖fderivWithin ℝ Φ S (τ, z) - fderivWithin ℝ Φ S (τ₀, z)‖ *
          ‖ContinuousLinearMap.inr ℝ ℝ ℂ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ η * 1 := mul_le_mul this.le (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ) (norm_nonneg _) hη.le
      _ = η := mul_one _

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (Φ : ℝ × ℂ → E) (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Ioo (-ε) ε) (η : ℝ) (hη : 0 < η) :
    ∃ σ > 0, ∀ τ ∈ Set.Ioo (-ε) ε, |τ - τ₀| < σ → ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Φ (τ, z) - Φ (τ₀, z)‖ ≤ η ∧
      ‖fderivWithin ℝ (fun w => Φ (τ, w)) (closedBall 0 1) z -
        fderivWithin ℝ (fun w => Φ (τ₀, w)) (closedBall 0 1) z‖ ≤ η :=
  exists_slice_C1_close_aux ε Φ hΦ τ₀ hτ₀ η hη
