-- Prove2me | solution 1 for SurrogateOps.Supplement.lemma_29
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T18:10:33.644813+00:00
-- url     : https://prove2.me/submissions/a7cd9783-357e-4b4a-812b-545e511fd3c7

import Mathlib

open scoped ENNReal

theorem solution {d m : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin d)) (Δbar : ℝ) (M : Fin m → ℝ)
    (hΔbar : 0 < Δbar) (hg : ContDiff ℝ 1 g)
    (hM : ∀ i, ∀ x ∈ Metric.closedBall x0 Δbar, ‖fderiv ℝ (fun y => g y i) x‖ ≤ M i) :
    ∀ Δ ∈ Set.Ioc 0 Δbar,
      g '' Metric.closedBall x0 Δ ⊆ Metric.closedBall (g x0) (Real.sqrt (∑ i, M i ^ 2) * Δ) := by
  rintro Δ ⟨hΔ0, hΔle⟩ z ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall] at hy ⊢
  have hg' : Differentiable ℝ g := hg.differentiable (by simp)
  have hdiff : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ (fun y => g y i) x := by
    intro i x
    have h : DifferentiableAt ℝ (fun y => g y i) x :=
      (PiLp.proj (𝕜 := ℝ) (p := (2 : ℝ≥0∞)) (β := fun _ : Fin m => ℝ) i).differentiableAt.comp
        (f := g) (x := x) (hg'.differentiableAt (x := x))
    simpa using h
  have hMnonneg : ∀ i, 0 ≤ M i := by
    intro i
    exact le_trans (norm_nonneg _) (hM i x0 (Metric.mem_closedBall_self hΔbar.le))
  have hsub : Metric.closedBall x0 Δ ⊆ Metric.closedBall x0 Δbar :=
    Metric.closedBall_subset_closedBall hΔle
  have hcomp : ∀ i, |g y i - g x0 i| ≤ M i * Δ := by
    intro i
    have hmvt : ‖(fun z => g z i) y - (fun z => g z i) x0‖ ≤ M i * ‖y - x0‖ :=
      (convex_closedBall x0 Δbar).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hdiff i x) (fun x hx => hM i x hx)
        (Metric.mem_closedBall_self hΔbar.le) (hsub hy)
    rw [Real.norm_eq_abs] at hmvt
    calc |g y i - g x0 i| ≤ M i * ‖y - x0‖ := hmvt
      _ = M i * dist y x0 := by rw [dist_eq_norm]
      _ ≤ M i * Δ := mul_le_mul_of_nonneg_left hy (hMnonneg i)
  have hsq : ∑ i, ((g y - g x0) i) ^ 2 ≤ (∑ i, M i ^ 2) * Δ ^ 2 := by
    have h1 : ∀ i, ((g y - g x0) i) ^ 2 ≤ (M i * Δ) ^ 2 := by
      intro i
      have h2 : |(g y - g x0) i| ≤ M i * Δ := by simpa using hcomp i
      have hc : 0 ≤ M i * Δ := mul_nonneg (hMnonneg i) hΔ0.le
      have h3 : |(g y - g x0) i| ≤ |M i * Δ| := by rwa [abs_of_nonneg hc]
      calc ((g y - g x0) i) ^ 2 = |(g y - g x0) i| ^ 2 := (sq_abs _).symm
        _ ≤ |M i * Δ| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = (M i * Δ) ^ 2 := sq_abs _
    calc ∑ i, ((g y - g x0) i) ^ 2 ≤ ∑ i, (M i * Δ) ^ 2 := Finset.sum_le_sum (fun i _ => h1 i)
      _ = (∑ i, M i ^ 2) * Δ ^ 2 := by
          rw [Finset.sum_mul]
          simp [mul_pow]
  have hnorm : ‖g y - g x0‖ ≤ Real.sqrt (∑ i, M i ^ 2) * Δ := by
    have h1 : ‖g y - g x0‖ = Real.sqrt (‖g y - g x0‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    rw [h1, EuclideanSpace.real_norm_sq_eq]
    calc Real.sqrt (∑ i, ((g y - g x0) i) ^ 2) ≤ Real.sqrt ((∑ i, M i ^ 2) * Δ ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i, M i ^ 2) * Δ := by
          rw [Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (M i))), Real.sqrt_sq hΔ0.le]
  rwa [dist_eq_norm]
