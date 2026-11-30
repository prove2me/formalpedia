-- Prove2me | solution 1 for IActThereforeIAm.contrastive_term_kde_limit
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:04:11.926605+00:00
-- url     : https://prove2.me/submissions/d8038774-6867-4a74-b5fe-152823105c38

import Mathlib
import Definitions.hex_a4.hex_61.Def_IActThereforeIAm_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace IActThereforeIAm

theorem _root_.solution {d : ℕ} (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (Zs : ℕ → Ω → Fin d → ℝ),
      (∀ k, Measurable (Zs k)) → ProbabilityTheory.iIndepFun Zs P → (∀ k, P.map (Zs k) = μ) →
      ∀ zt : Fin d → ℝ, ∀ᵐ w ∂P,
        Tendsto (fun K => contrastiveU σ τ zt (fun k => Zs k w) K) atTop
          (𝓝 (Real.log (kernelSmoothed μ (Real.sqrt (τ * σ ^ 2)) zt) + C)) := by
  classical
  let b := Real.sqrt (τ * σ ^ 2)
  let B := (2 * Real.pi * b ^ 2) ^ (-(d : ℝ) / 2)
  let D := Real.exp (-((d : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2)) / τ)
  have hb : b ^ 2 = τ * σ ^ 2 := Real.sq_sqrt (by positivity)
  have hB : 0 < B := by dsimp [B]; rw [hb]; positivity
  have hD : 0 < D := Real.exp_pos _
  refine ⟨Real.log D - Real.log B, ?_⟩
  intro Ω _ P _ μ _ Zs hm hi hl zt
  let F := fun z : Fin d → ℝ => Real.exp (-sqNorm (z - zt) / (2 * b ^ 2))
  have hF : Measurable F := by unfold F sqNorm; fun_prop
  have hbound (z) : ‖F z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    apply div_nonpos_of_nonpos_of_nonneg
    · apply neg_nonpos.mpr; unfold sqNorm; positivity
    · positivity
  have hint : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1 (.of_forall hbound)
  have hpos : 0 < ∫ z, F z ∂μ := integral_exp_pos hint
  have hweight (z) : Real.exp (-gaussNLL σ zt z / τ) = D * F z := by
    dsimp [D, F, gaussNLL]
    rw [← Real.exp_add, hb]
    congr 1
    field_simp
    <;> ring
  have he : (∫ w, (F ∘ Zs 0) w ∂P) = ∫ z, F z ∂μ := by
    rw [← hl 0, integral_map (hm 0).aemeasurable hF.aestronglyMeasurable]; rfl
  have hint0 : Integrable (F ∘ Zs 0) P :=
    Integrable.of_bound (hF.comp (hm 0)).aestronglyMeasurable 1 (.of_forall fun w => hbound _)
  have hd (i : ℕ) : ProbabilityTheory.IdentDistrib (F ∘ Zs i) (F ∘ Zs 0) P P :=
    (show ProbabilityTheory.IdentDistrib (Zs i) (Zs 0) P P from
      ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hl i).trans (hl 0).symm⟩).comp hF
  have hs := ProbabilityTheory.strong_law_ae (fun i => F ∘ Zs i) hint0
    (fun i j hij => (hi.comp (fun _ => F) (fun _ => hF)).indepFun hij) hd
  rw [he] at hs
  have hk : kernelSmoothed μ b zt = B * ∫ z, F z ∂μ := by
    unfold kernelSmoothed gaussKernel; exact integral_const_mul _ _
  filter_upwards [hs] with w hw
  have ht := (Real.continuousAt_log (mul_pos hD hpos).ne').tendsto.comp (hw.const_mul D)
  rw [show Real.sqrt (τ * σ ^ 2) = b from rfl, hk, Real.log_mul hB.ne' hpos.ne']
  convert ht using 1
  · ext n
    simp only [Function.comp_apply, contrastiveU, hweight, ← Finset.mul_sum, one_div, smul_eq_mul]
    congr 1
    ring
  · rw [Real.log_mul hD.ne' hpos.ne']
    congr 1
    ring

end IActThereforeIAm
