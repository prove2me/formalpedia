-- Prove2me | solution 1 for LeastSquares.localGaussianComplexity_integrand_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:21.311157+00:00
-- url     : https://prove2.me/submissions/b056157d-bdad-466d-98ad-87eced363822

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_53.hex_f4.Thm_LeastSquares_euclideanNorm_nonneg
import Theorems.hex_56.hex_54.Thm_LeastSquares_euclideanNorm_integrable_stdGaussianPi
import Theorems.hex_4a.hex_63.Thm_LeastSquares_empiricalProcess_le_delta_norm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 < δ) (x : Fin n → X) :
    Integrable (fun w => ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) (stdGaussianPi n) := by
  by_cases hn : n = 0
  case pos =>
    subst hn
    have hfun :
        (fun w : Fin 0 → ℝ => ⨆ g ∈ localizedBall H δ x,
          |(((0 : ℕ) : ℝ))⁻¹ * ∑ i : Fin 0, w i * g (x i)|) = fun _ => 0 := by
      funext w
      simp only [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
      conv_lhs => rw [show (fun g => ⨆ (_ : g ∈ localizedBall H δ x), (0 : ℝ)) = fun _ => 0 from by
        ext g; by_cases hg : g ∈ localizedBall H δ x <;> simp [ciSup_neg, *]]
      exact Real.iSup_const_zero
    rw [hfun]
    exact
      (integrable_const (0 : ℝ) :
        Integrable (0 : (Fin 0 → ℝ) → ℝ) (stdGaussianPi 0))
  case neg =>
    push Not at hn
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h_bound_int : Integrable (fun w => δ / Real.sqrt n * euclideanNorm n w) (stdGaussianPi n) :=
      (euclideanNorm_integrable_stdGaussianPi n).const_mul _
    apply Integrable.mono' h_bound_int
    · set F : (Fin n → ℝ) → ℝ := fun w => ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|
      set f : (X → ℝ) → (Fin n → ℝ) → ℝ := fun g w => ⨆ (_ : g ∈ localizedBall H δ x),
          |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|
      have h_bdd : ∀ w, BddAbove (Set.range fun g => f g w) := fun w => by
        use δ / Real.sqrt n * euclideanNorm n w
        intro r hr
        obtain ⟨g, rfl⟩ := hr
        by_cases hg : g ∈ localizedBall H δ x
        · show f g w ≤ _
          simp only [f, ciSup_pos hg]
          exact empiricalProcess_le_delta_norm n hn_pos x H δ hδ g hg w
        · show f g w ≤ _
          simp only [f, ciSup_neg hg, Real.sSup_empty]
          apply mul_nonneg (div_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _)) (euclideanNorm_nonneg _ _)
      have h_lsc : LowerSemicontinuous F := by
        have heq : F = fun w => ⨆ g, f g w := by ext w; rfl
        rw [heq]; apply lowerSemicontinuous_ciSup h_bdd; intro g
        by_cases hg : g ∈ localizedBall H δ x
        · have heq2 : f g = (fun w => |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * (g (x i))|) := by
            ext w; simp only [f, ciSup_pos hg]
          rw [heq2]; apply Continuous.lowerSemicontinuous; apply Continuous.abs
          apply continuous_const.mul; apply continuous_finsetSum _ (fun i _ => ?_)
          exact continuous_apply i |>.mul continuous_const
        · have heq2 : f g = (fun _ => (0 : ℝ)) := by
            ext w; simp only [f, ciSup_neg hg, Real.sSup_empty]
          rw [heq2]; exact lowerSemicontinuous_const
      exact h_lsc.measurable.aestronglyMeasurable
    · filter_upwards with w
      rw [Real.norm_eq_abs]
      have h_sup_nonneg : 0 ≤ ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
        apply Real.iSup_nonneg; intro g
        by_cases hg : g ∈ localizedBall H δ x
        · simp only [ciSup_pos hg]; exact abs_nonneg _
        · rw [ciSup_neg hg, Real.sSup_empty]
      rw [abs_of_nonneg h_sup_nonneg]
      apply Real.iSup_le
      · intro g; by_cases hg : g ∈ localizedBall H δ x
        · simp only [ciSup_pos hg]; exact empiricalProcess_le_delta_norm n hn_pos x H δ hδ g hg w
        · rw [ciSup_neg hg, Real.sSup_empty]
          apply mul_nonneg (div_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _)) (euclideanNorm_nonneg _ _)
      · apply mul_nonneg (div_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _)) (euclideanNorm_nonneg _ _)
end LeastSquares
