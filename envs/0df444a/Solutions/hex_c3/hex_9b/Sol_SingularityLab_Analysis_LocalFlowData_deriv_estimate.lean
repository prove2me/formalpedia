-- Prove2me | solution 1 for SingularityLab.Analysis.LocalFlowData.deriv_estimate
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:21:33.481997+00:00
-- url     : https://prove2.me/submissions/8ef77e1b-56a9-41cb-bcfc-1889369423fc

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Theorems.hex_d3.hex_9e.Thm_SingularityLab_Analysis_norm_le_sym

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]





namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}



private theorem hasFDerivAt_f (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {y : F} (hy : y ∈ W) :
    HasFDerivAt f (fderiv ℝ f y) y :=
  ((D.c1.differentiableOn one_ne_zero y hy).differentiableAt
    (D.isOpen.mem_nhds hy)).hasFDerivAt



/-- Uniform continuity of `Df` on the compact ball. -/
private theorem unif_Df (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ u ∈ closedBall x₀ R, ∀ v ∈ closedBall x₀ R, dist u v < δ →
      ‖fderiv ℝ f u - fderiv ℝ f v‖ < θ := by
  have hDf : ContinuousOn (fderiv ℝ f) (closedBall x₀ R) :=
    (D.c1.continuousOn_fderiv_of_isOpen D.isOpen le_rfl).mono D.hRW
  have hu := (isCompact_closedBall x₀ R).uniformContinuousOn_of_continuous hDf
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu θ hθ
  exact ⟨δ, hδ, fun u hu v hv huv => by simpa [dist_eq_norm] using h u hu v hv huv⟩

/-- Linearization remainder of `f` on the convex ball: `‖f b − f a − Df(a)(b − a)‖ ≤ θ‖b − a‖`
when `Df` varies by less than `θ` within distance `‖b − a‖` of `a`. -/
private theorem remainder_le (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ δ : ℝ}
    (hδ : ∀ u ∈ closedBall x₀ R, ∀ v ∈ closedBall x₀ R, dist u v < δ →
      ‖fderiv ℝ f u - fderiv ℝ f v‖ < θ)
    {a b : F} (ha : a ∈ closedBall x₀ R) (hb : b ∈ closedBall x₀ R) (hab : ‖b - a‖ < δ) :
    ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤ θ * ‖b - a‖ := by
  set s := closedBall x₀ R ∩ closedBall a ‖b - a‖
  have hs : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have has : a ∈ s := ⟨ha, mem_closedBall_self (norm_nonneg _)⟩
  have hbs : b ∈ s := ⟨hb, by rw [mem_closedBall, dist_eq_norm]⟩
  refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderiv ℝ f)
    (fun w hw => (D.hasFDerivAt_f (D.hRW hw.1)).hasFDerivWithinAt) (fun w hw => ?_) has hbs
  have hw2 : dist w a < δ := lt_of_le_of_lt (mem_closedBall.1 hw.2) hab
  exact (hδ w hw.1 a ha hw2).le

/-- **First-variation estimate**, uniform in time. -/
private theorem __p2m_sourceProof_371d516617e8c07e (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖y - x‖ < δ →
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖α y t - α x t - Y x t (y - x)‖ ≤ θ * ‖y - x‖ := by
  set M := ((L' : ℝ) + 1) * (T + 1) * Real.exp (C * T) with hM
  have hMpos : 0 < M :=
    mul_pos (mul_pos (by positivity) (by linarith [D.hT])) (Real.exp_pos _)
  set θ₁ := θ / M
  have hθ₁ : 0 < θ₁ := div_pos hθ hMpos
  obtain ⟨δ₁, hδ₁, hu⟩ := D.unif_Df hθ₁
  refine ⟨δ₁ / ((L' : ℝ) + 1), div_pos hδ₁ (by positivity), fun x hx y hy hxy t ht => ?_⟩
  have hdist : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖α y s - α x s‖ ≤ L' * ‖y - x‖ := fun s hs => by
    simpa [dist_eq_norm] using (D.lip s hs).dist_le_mul y hy x hx
  have hsmall : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖α y s - α x s‖ < δ₁ := fun s hs => by
    have h1 : (L' : ℝ) * ‖y - x‖ < δ₁ := by
      have hL1 : (0 : ℝ) < L' + 1 := by positivity
      calc (L' : ℝ) * ‖y - x‖ ≤ (L' + 1) * ‖y - x‖ := by
            gcongr; linarith
        _ < (L' + 1) * (δ₁ / (L' + 1)) := by gcongr
        _ = δ₁ := by field_simp
    exact lt_of_le_of_lt (hdist s hs) h1
  set ρ : ℝ → F := fun s => α y s - α x s - Y x s (y - x)
  set ρ' : ℝ → F := fun s => f (α y s) - f (α x s) - fderiv ℝ f (α x s) (Y x s (y - x))
  have hρd : ∀ s ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt ρ (ρ' s) (Icc (t₀ - T) (t₀ + T)) s := by
    intro s hs
    have hY' := (D.Yderiv x hx s hs).clm_apply (hasDerivWithinAt_const s _ (y - x))
    have h := ((D.deriv y hy s hs).sub (D.deriv x hx s hs)).sub hY'
    exact h.congr_deriv (by simp [ρ'])
  have hρb : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖ρ' s‖ ≤ C * ‖ρ s‖ + θ₁ * (L' * ‖y - x‖) := by
    intro s hs
    have hsplit : ρ' s = (f (α y s) - f (α x s) - fderiv ℝ f (α x s) (α y s - α x s)) +
        fderiv ℝ f (α x s) (ρ s) := by
      simp only [ρ', ρ, map_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖f (α y s) - f (α x s) - fderiv ℝ f (α x s) (α y s - α x s)‖ ≤
        θ₁ * (L' * ‖y - x‖) :=
      (D.remainder_le hu (D.mem x hx s hs) (D.mem y hy s hs) (hsmall s hs)).trans
        (mul_le_mul_of_nonneg_left (hdist s hs) hθ₁.le)
    have h2 : ‖fderiv ℝ f (α x s) (ρ s)‖ ≤ C * ‖ρ s‖ :=
      ((fderiv ℝ f (α x s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (D.hCb _ (D.mem x hx s hs)) (norm_nonneg _))
    linarith
  have hρ0 : ‖ρ t₀‖ ≤ 0 := by
    simp [ρ, D.init x hx, D.init y hy, D.Yinit x hx]
  have hbound := norm_le_sym (r := ρ) (r' := ρ') D.hT.le le_rfl D.hC
    (by positivity) hρd hρb hρ0 t ht
  calc ‖α y t - α x t - Y x t (y - x)‖ = ‖ρ t‖ := rfl
    _ ≤ (0 + θ₁ * (L' * ‖y - x‖) * T) * Real.exp (C * T) := hbound
    _ ≤ θ * ‖y - x‖ := by
      have hθM : θ₁ * M = θ := div_mul_cancel₀ θ hMpos.ne'
      have hk : (0 + θ₁ * (L' * ‖y - x‖) * T) * Real.exp (C * T) ≤ θ₁ * M * ‖y - x‖ := by
        rw [hM]
        have he := Real.exp_pos (C * T)
        have hn := norm_nonneg (y - x)
        have hL0 : (0 : ℝ) ≤ L' := L'.2
        have hTn := D.hT.le
        nlinarith [mul_nonneg (mul_nonneg hθ₁.le hn) he.le,
          mul_nonneg (mul_nonneg (mul_nonneg hθ₁.le hn) he.le) hL0,
          mul_nonneg (mul_nonneg (mul_nonneg hθ₁.le hn) he.le) hTn,
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ₁.le hn) he.le) hTn) hL0]
      rw [hθM] at hk; exact hk



end LocalFlowData

end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_371d516617e8c07e) := @SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_371d516617e8c07e
