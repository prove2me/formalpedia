-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_31
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:43:41.029643+00:00
-- url     : https://prove2.me/submissions/4a3e0d79-9e49-486d-a3ae-ebe44fb7b0a0

import Mathlib
import Definitions.hex_54.hex_6d.Def_SurrogateOps_GradAccAt
import Definitions.hex_40.hex_fd.Def_SurrogateOps_Supplement_VecGradAccAt

open SurrogateOps
open SurrogateOps.Supplement

/-- **Theorem 31 (Gradient accuracy at `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of Surrogate
Models Constructed through Operations on Sub-models, arXiv:2112.08411v1, Theorem 31, p.20 (standing
assumptions of §5, p.18).
For `f₁ : ℝ^d → ℝ^m`, `f₂ : ℝ^m → ℝ` in `C¹`, `F = f₂ ∘ f₁`, `F̃_Δ = f̃_{2,Δ} ∘ f̃_{1,Δ}`, models
exact at `x0` and at `f₁(x0)` respectively, and `N^g_F = min{N^g_1, N^g_2}`:
`‖∇F(x0) - ∇F̃_Δ(x0)‖ ≤ K Δ^{N^g_F}` with
`K = ‖∇f₂(f₁(x0))‖ κ^g_1 Δ̄^{N^g_1 - N^g_F} + M_{∇f̃₁}(x0) κ^g_2 Δ̄^{N^g_2 - N^g_F}`, and `{F̃_Δ}` provides
order-`N^g_F` gradient accuracy of `F` at `x0`.

**Formalization Note.** Order-∞ function accuracy with constant `0` is the equality of model and
function at the point (p.6). `∇f₁` is the Jacobian `fderiv ℝ f₁ x0 : ℝ^d →L[ℝ] ℝ^m` with its operator
norm. `Mgt₁` is `M_{∇f̃₁}(x0)`, a uniform bound of `‖∇f̃_{1,Δ}(x0)‖` (Corollary 5), stated as a
hypothesis. `hm₁`, `hm₂` state that the model derivatives at `x0` and `f₁(x0)` exist. -/
theorem solution {d m : ℕ} (f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (f₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (fm₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (fm₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Ng₁ Ng₂ κg₁ κg₂ Mgt₁ NF K : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, DifferentiableAt ℝ (fm₁ Δ) x0)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, DifferentiableAt ℝ (fm₂ Δ) (f₁ x0))
    (he₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₁ Δ x0 = f₁ x0)
    (he₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₂ Δ (f₁ x0) = f₂ (f₁ x0))
    (hg₁ : VecGradAccAt f₁ fm₁ x0 Δbar Ng₁ κg₁)
    (hg₂ : GradAccAt f₂ fm₂ (f₁ x0) Δbar Ng₂ κg₂)
    (hMgt₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fm₁ Δ) x0‖ ≤ Mgt₁)
    (hNF : NF = min Ng₁ Ng₂)
    (hK : K = ‖fderiv ℝ f₂ (f₁ x0)‖ * κg₁ * Δbar ^ (Ng₁ - NF) + Mgt₁ * κg₂ * Δbar ^ (Ng₂ - NF)) :
    (∀ Δ ∈ Set.Ioc 0 Δbar,
      ‖fderiv ℝ (fun x => f₂ (f₁ x)) x0 - fderiv ℝ (fun x => fm₂ Δ (fm₁ Δ x)) x0‖
        ≤ K * Δ ^ NF) ∧
    ∃ κ, GradAccAt (fun x => f₂ (f₁ x)) (fun Δ x => fm₂ Δ (fm₁ Δ x)) x0 Δbar NF κ := by
      obtain ⟨hN₁, hκ₁, hb₁⟩ := hg₁
      obtain ⟨hN₂, hκ₂, hb₂⟩ := hg₂
      have hΔbarmem : Δbar ∈ Set.Ioc 0 Δbar := ⟨hΔbar, le_rfl⟩
      have hM0 : 0 ≤ Mgt₁ := le_trans (norm_nonneg _) (hMgt₁ Δbar hΔbarmem)
      have hNF0 : 0 ≤ NF := by rw [hNF]; exact le_min hN₁ hN₂
      have hd₁ : DifferentiableAt ℝ f₁ x0 := (hf₁.differentiable one_ne_zero) x0
      have hd₂ : DifferentiableAt ℝ f₂ (f₁ x0) := (hf₂.differentiable one_ne_zero) (f₁ x0)
      have hpow : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ N : ℝ, NF ≤ N →
          Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
        intro Δ hΔ N hN
        have h1 : Δ ^ N = Δ ^ (N - NF) * Δ ^ NF := by
          rw [← Real.rpow_add hΔ.1]; congr 1; ring
        rw [h1]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΔ.1.le _)
        exact Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)
      have main : ∀ Δ ∈ Set.Ioc 0 Δbar,
          ‖fderiv ℝ (fun x => f₂ (f₁ x)) x0 - fderiv ℝ (fun x => fm₂ Δ (fm₁ Δ x)) x0‖
            ≤ K * Δ ^ NF := by
        intro Δ hΔ
        have hc1 : fderiv ℝ (fun x => f₂ (f₁ x)) x0 = (fderiv ℝ f₂ (f₁ x0)).comp (fderiv ℝ f₁ x0) :=
          fderiv_comp x0 hd₂ hd₁
        have hd₂' : DifferentiableAt ℝ (fm₂ Δ) (fm₁ Δ x0) := by rw [he₁ Δ hΔ]; exact hm₂ Δ hΔ
        have hc2 : fderiv ℝ (fun x => fm₂ Δ (fm₁ Δ x)) x0
            = (fderiv ℝ (fm₂ Δ) (f₁ x0)).comp (fderiv ℝ (fm₁ Δ) x0) := by
          rw [← he₁ Δ hΔ]; exact fderiv_comp x0 hd₂' (hm₁ Δ hΔ)
        rw [hc1, hc2]
        set A := fderiv ℝ f₂ (f₁ x0)
        set B := fderiv ℝ f₁ x0
        set A' := fderiv ℝ (fm₂ Δ) (f₁ x0)
        set B' := fderiv ℝ (fm₁ Δ) x0
        have hsplit : A.comp B - A'.comp B' = A.comp (B - B') + (A - A').comp B' := by
          ext x; simp
        rw [hsplit]
        have e1 : ‖A.comp (B - B')‖ ≤ ‖A‖ * (κg₁ * Δ ^ Ng₁) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (hb₁ Δ hΔ) (norm_nonneg _))
        have e2 : ‖(A - A').comp B'‖ ≤ (κg₂ * Δ ^ Ng₂) * Mgt₁ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hb₂ Δ hΔ) (hMgt₁ Δ hΔ) (norm_nonneg _)
              (mul_nonneg hκ₂ (Real.rpow_nonneg hΔ.1.le _)))
        have p1 := hpow Δ hΔ Ng₁ (by rw [hNF]; exact min_le_left _ _)
        have p2 := hpow Δ hΔ Ng₂ (by rw [hNF]; exact min_le_right _ _)
        have q1 : ‖A‖ * (κg₁ * Δ ^ Ng₁) ≤ ‖A‖ * κg₁ * Δbar ^ (Ng₁ - NF) * Δ ^ NF := by
          have := mul_le_mul_of_nonneg_left p1 (mul_nonneg (norm_nonneg A) hκ₁)
          nlinarith
        have q2 : (κg₂ * Δ ^ Ng₂) * Mgt₁ ≤ Mgt₁ * κg₂ * Δbar ^ (Ng₂ - NF) * Δ ^ NF := by
          have := mul_le_mul_of_nonneg_left p2 (mul_nonneg hM0 hκ₂)
          nlinarith
        calc _ ≤ ‖A.comp (B - B')‖ + ‖(A - A').comp B'‖ := norm_add_le _ _
          _ ≤ _ := by rw [hK]; nlinarith
      refine ⟨main, K, hNF0, ?_, main⟩
      rw [hK]
      have := Real.rpow_nonneg hΔbar.le (Ng₁ - NF)
      have := Real.rpow_nonneg hΔbar.le (Ng₂ - NF)
      have := norm_nonneg (fderiv ℝ f₂ (f₁ x0))
      positivity
