-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_taylorChart_of_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T17:49:17.828866+00:00
-- url     : https://prove2.me/submissions/8079484c-dfce-4f37-a301-f17e6723933e

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem bchTay_bound_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Continuous f)
    (hc : HasCompactSupport f) : ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

theorem bchTay_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Differentiable ℝ f) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (a b : E) : ‖f a - f b‖ ≤ C * ‖a - b‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) (fun x _ => hC x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)

theorem exists_bound_taylorChart_of_hasCompactSupport_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (u₀ : ℂ → E) (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      ContDiffOn ℝ ∞ (fun z => u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) -
        fderiv ℝ F (u₀ z) (ξ z))) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ‖u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) - fderiv ℝ F (u₀ z) (ξ z)) - u₀ z‖ ≤
          K * ‖ξ z‖ ∧
        ‖fderivWithin ℝ (fun w => u₀ w + ξ w + (F (u₀ w + ξ w) - F (u₀ w) -
            fderiv ℝ F (u₀ w) (ξ w))) (closedBall 0 1) z -
          fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
          K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) := by
  set s : Set ℂ := closedBall 0 1 with hs
  have hU : UniqueDiffOn ℝ s :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, by rw [hs, interior_closedBall (0 : ℂ) one_ne_zero]; exact mem_ball_self one_pos⟩
  have hDF : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) le_rfl
  have hD2F : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ F)) := hDF.fderiv_right (m := ∞) le_rfl
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hDFd : Differentiable ℝ (fderiv ℝ F) := hDF.differentiable (by simp)
  obtain ⟨M1, hM1, hM1b⟩ := bchTay_bound_of_hasCompactSupport hDF.continuous (hFc.fderiv (𝕜 := ℝ))
  obtain ⟨M2, hM2, hM2b⟩ :=
    bchTay_bound_of_hasCompactSupport hD2F.continuous ((hFc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hcont : ContinuousOn (fderivWithin ℝ u₀ s) s :=
    hu₀.continuousOn_fderivWithin hU (by simp)
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  set B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBb : ∀ z ∈ s, ‖fderivWithin ℝ u₀ s z‖ ≤ B := fun z hz => (hB₀ z hz).trans (le_max_left _ _)
  refine ⟨1 + 2 * M1 + 2 * M2 * B, by positivity, ?_⟩
  intro ξ hξ
  refine ⟨?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z => u₀ z + ξ z) s := hu₀.add hξ
    have h2 : ContDiffOn ℝ ∞ (fun z => F (u₀ z + ξ z)) s := hF.comp_contDiffOn h1
    have h3 : ContDiffOn ℝ ∞ (fun z => F (u₀ z)) s := hF.comp_contDiffOn hu₀
    have h4 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F (u₀ z) (ξ z)) s :=
      (hDF.comp_contDiffOn hu₀).clm_apply hξ
    exact h1.add ((h2.sub h3).sub h4)
  intro z hz
  have hxi : ‖ξ z‖ ≥ 0 := norm_nonneg _
  refine ⟨?_, ?_⟩
  · have he : u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) - fderiv ℝ F (u₀ z) (ξ z)) - u₀ z =
        ξ z + (F (u₀ z + ξ z) - F (u₀ z)) - fderiv ℝ F (u₀ z) (ξ z) := by abel
    rw [he]
    have h1 : ‖F (u₀ z + ξ z) - F (u₀ z)‖ ≤ M1 * ‖ξ z‖ := by
      have := bchTay_lip hFd hM1b (u₀ z + ξ z) (u₀ z); simpa using this
    have h2 : ‖fderiv ℝ F (u₀ z) (ξ z)‖ ≤ M1 * ‖ξ z‖ :=
      ((fderiv ℝ F (u₀ z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM1b _) hxi)
    calc ‖ξ z + (F (u₀ z + ξ z) - F (u₀ z)) - fderiv ℝ F (u₀ z) (ξ z)‖
        ≤ ‖ξ z‖ + ‖F (u₀ z + ξ z) - F (u₀ z)‖ + ‖fderiv ℝ F (u₀ z) (ξ z)‖ := by
          have := norm_sub_le (ξ z + (F (u₀ z + ξ z) - F (u₀ z))) (fderiv ℝ F (u₀ z) (ξ z))
          have := norm_add_le (ξ z) (F (u₀ z + ξ z) - F (u₀ z))
          linarith
      _ ≤ ‖ξ z‖ + M1 * ‖ξ z‖ + M1 * ‖ξ z‖ := by linarith
      _ ≤ (1 + 2 * M1 + 2 * M2 * B) * ‖ξ z‖ := by
          have h0 := mul_nonneg (mul_nonneg hM2 hB) hxi
          have : (1 + 2 * M1 + 2 * M2 * B) * ‖ξ z‖ =
            ‖ξ z‖ + M1 * ‖ξ z‖ + M1 * ‖ξ z‖ + 2 * (M2 * B * ‖ξ z‖) := by ring
          linarith
  · set U' := fderivWithin ℝ u₀ s z
    set X' := fderivWithin ℝ ξ s z
    have hu : HasFDerivWithinAt u₀ U' s z :=
      ((hu₀.differentiableOn (by simp)) z hz).hasFDerivWithinAt
    have hx : HasFDerivWithinAt ξ X' s z :=
      ((hξ.differentiableOn (by simp)) z hz).hasFDerivWithinAt
    set a := u₀ z + ξ z
    set b := u₀ z
    have hF1 : HasFDerivWithinAt (fun w => F (u₀ w + ξ w)) ((fderiv ℝ F a).comp (U' + X')) s z :=
      (hFd a).hasFDerivAt.comp_hasFDerivWithinAt z (hu.add hx)
    have hF2 : HasFDerivWithinAt (fun w => F (u₀ w)) ((fderiv ℝ F b).comp U') s z :=
      (hFd b).hasFDerivAt.comp_hasFDerivWithinAt z hu
    have hF3 : HasFDerivWithinAt (fun w => fderiv ℝ F (u₀ w) (ξ w))
        ((fderiv ℝ F b).comp X' + ((fderiv ℝ (fderiv ℝ F) b).comp U').flip (ξ z)) s z :=
      ((hDFd b).hasFDerivAt.comp_hasFDerivWithinAt z hu).clm_apply hx
    have htot := (hu.add hx).add ((hF1.sub hF2).sub hF3)
    have hfd : fderivWithin ℝ (fun w => u₀ w + ξ w + (F (u₀ w + ξ w) - F (u₀ w) -
        fderiv ℝ F (u₀ w) (ξ w))) s z =
        U' + X' + ((fderiv ℝ F a).comp (U' + X') - (fderiv ℝ F b).comp U' -
          ((fderiv ℝ F b).comp X' + ((fderiv ℝ (fderiv ℝ F) b).comp U').flip (ξ z))) :=
      htot.fderivWithin (hU z hz)
    rw [hfd]
    set D := fderiv ℝ F a - fderiv ℝ F b
    have hid : U' + X' + ((fderiv ℝ F a).comp (U' + X') - (fderiv ℝ F b).comp U' -
          ((fderiv ℝ F b).comp X' + ((fderiv ℝ (fderiv ℝ F) b).comp U').flip (ξ z))) - U' =
        X' + D.comp U' + D.comp X' - ((fderiv ℝ (fderiv ℝ F) b).comp U').flip (ξ z) := by
      ext h
      simp only [D, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, map_add]
      abel
    rw [hid]
    have hD1 : ‖D‖ ≤ M2 * ‖ξ z‖ := by
      have := bchTay_lip hDFd hM2b a b; simpa [a, b] using this
    have hD2 : ‖D‖ ≤ 2 * M1 :=
      (norm_sub_le _ _).trans (by linarith [hM1b a, hM1b b])
    have hUb : ‖U'‖ ≤ B := hBb z hz
    have hX : ‖X'‖ ≥ 0 := norm_nonneg _
    have hT1 : ‖D.comp U'‖ ≤ M2 * ‖ξ z‖ * B :=
      (D.opNorm_comp_le U').trans (mul_le_mul hD1 hUb (norm_nonneg _) (by positivity))
    have hT2 : ‖D.comp X'‖ ≤ 2 * M1 * ‖X'‖ :=
      (D.opNorm_comp_le X').trans (mul_le_mul_of_nonneg_right hD2 hX)
    have hT3 : ‖((fderiv ℝ (fderiv ℝ F) b).comp U').flip (ξ z)‖ ≤ M2 * B * ‖ξ z‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      refine mul_le_mul_of_nonneg_right ?_ hxi
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hM2b b) hUb (norm_nonneg _) hM2)
    calc ‖X' + D.comp U' + D.comp X' - ((fderiv ℝ (fderiv ℝ F) b).comp U').flip (ξ z)‖
        ≤ ‖X'‖ + ‖D.comp U'‖ + ‖D.comp X'‖ +
            ‖((fderiv ℝ (fderiv ℝ F) b).comp U').flip (ξ z)‖ := by
          have := norm_sub_le (X' + D.comp U' + D.comp X')
            (((fderiv ℝ (fderiv ℝ F) b).comp U').flip (ξ z))
          have := norm_add_le (X' + D.comp U') (D.comp X')
          have := norm_add_le X' (D.comp U')
          linarith
      _ ≤ ‖X'‖ + M2 * ‖ξ z‖ * B + 2 * M1 * ‖X'‖ + M2 * B * ‖ξ z‖ := by linarith
      _ ≤ (1 + 2 * M1 + 2 * M2 * B) * (‖ξ z‖ + ‖X'‖) := by
          have h0 := mul_nonneg hM1 hxi
          have h1 := mul_nonneg (mul_nonneg hM2 hB) hX
          have : (1 + 2 * M1 + 2 * M2 * B) * (‖ξ z‖ + ‖X'‖) =
            ‖X'‖ + M2 * ‖ξ z‖ * B + 2 * M1 * ‖X'‖ + M2 * B * ‖ξ z‖ +
              (‖ξ z‖ + 2 * (M1 * ‖ξ z‖) + 2 * (M2 * B * ‖X'‖)) := by ring
          linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (u₀ : ℂ → E) (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      ContDiffOn ℝ ∞ (fun z => u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) -
        fderiv ℝ F (u₀ z) (ξ z))) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ‖u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) - fderiv ℝ F (u₀ z) (ξ z)) - u₀ z‖ ≤
          K * ‖ξ z‖ ∧
        ‖fderivWithin ℝ (fun w => u₀ w + ξ w + (F (u₀ w + ξ w) - F (u₀ w) -
            fderiv ℝ F (u₀ w) (ξ w))) (closedBall 0 1) z -
          fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
          K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) :=
  exists_bound_taylorChart_of_hasCompactSupport_aux F hF hFc u₀ hu₀
