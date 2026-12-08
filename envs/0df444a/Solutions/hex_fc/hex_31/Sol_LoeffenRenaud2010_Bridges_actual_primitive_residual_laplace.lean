-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_primitive_residual_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:48:09.82681+00:00
-- url     : https://prove2.me/submissions/0cfee2f1-7620-422c-af4e-72e762216e29

import Theorems.hex_1e.hex_86.Thm_LoeffenRenaud2010_Bridges_actual_scale_primitive_weighted_jump_laplace
import Theorems.hex_a5.hex_26.Thm_LoeffenRenaud2010_Bridges_actual_primitive_residual_transform_algebra
import Theorems.hex_01.hex_2b.Thm_LoeffenRenaud2010_Bridges_scale_primitive_continuous_derivative
import Theorems.hex_a0.hex_1f.Thm_AvramDividend_Classical_chat07_scale_weighted_deriv_integrable_positive_halfline
import Theorems.hex_5f.hex_43.Thm_AvramDividend_Classical_bv_scale_weighted_deriv_transform_of_boundary
import Theorems.hex_e2.hex_63.Thm_AvramDividend_Classical_avram_wave4_p2_source_scale_primitive_shifted_laplace_integrable
import Theorems.hex_45.hex_9c.Thm_AvramDividend_Classical_avram_wave4_p2_source_scale_primitive_shifted_laplace_transform
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hC : ContDiffOn ℝ 1 W (Ioi 0)) (hσ0 : X.σ^2*W 0 = 0)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (θ : ℝ) (hθ : 0 < θ) (hqθ : q < X.ψ θ) :
    let I := LoeffenRenaud2010.integratedScale W
    IntegrableOn (fun t => Real.exp (-(θ*t))*(X.generator I t-q*I t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-(θ*t))*(X.generator I t-q*I t)) = 1/θ := by
  let I := LoeffenRenaud2010.integratedScale W
  let c := (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)
  let J := fun t => ∫ y in Iio (0 : ℝ), I (t+y)-I t-W t*y*c y ∂X.ν
  have hI := (LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative W hW.2.2.1).2
  obtain ⟨hWi,hWt⟩ := hW.2.2.2.2 θ hθ.le hqθ
  have hD (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt W (deriv W t) t :=
    (((hC.differentiableOn (by norm_num)) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hI_D (t : ℝ) (ht : 0 < t) : deriv I t = W t ∧ iteratedDeriv 2 I t = deriv W t := by
    refine ⟨(hI t ht).deriv,?_⟩
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with z hz
    exact (hI z hz).deriv
  have hI_J (t : ℝ) (ht : 0 < t) :
      (∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand I t y ∂X.ν) = J t := by
    simp only [J,c,SpectrallyNegativeLevy.generatorIntegrand,(hI_D t ht).1]
  have hIi : IntegrableOn (fun t => Real.exp (-(θ*t))*I t) (Ioi 0) := by
    simpa [I,LoeffenRenaud2010.integratedScale] using
      AvramDividend.Classical.avram_wave4_p2_source_scale_primitive_shifted_laplace_integrable
        X q W hW θ 0 hθ hqθ le_rfl
  have hIt : (∫ t in Ioi (0 : ℝ), Real.exp (-(θ*t))*I t) = (X.ψ θ-q)⁻¹/θ := by
    simpa [I,LoeffenRenaud2010.integratedScale] using
      AvramDividend.Classical.avram_wave4_p2_source_scale_primitive_shifted_laplace_transform
        X q W hW θ 0 hθ hqθ le_rfl
  have hDi := AvramDividend.Classical.chat07_scale_weighted_deriv_integrable_positive_halfline X q W hW θ hθ.le hqθ
  have hDt := AvramDividend.Classical.bv_scale_weighted_deriv_transform_of_boundary X q W hW
    θ hθ.le hqθ (hW.2.2.1 0 (mem_Ici.mpr le_rfl)) hD hWi hWt
  obtain ⟨hJi,hJt⟩ := LoeffenRenaud2010.Bridges.actual_scale_primitive_weighted_jump_laplace X q W hW θ hθ hqθ
  exact LoeffenRenaud2010.Bridges.actual_primitive_residual_transform_algebra X q θ (W 0)
    hθ hqθ hσ0 I W (deriv W) J hI_D hI_J hIi hWi hDi hJi hIt hWt hDt hJt
