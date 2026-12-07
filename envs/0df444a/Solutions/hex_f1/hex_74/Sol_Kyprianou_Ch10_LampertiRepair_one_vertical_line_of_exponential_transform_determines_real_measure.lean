-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.one_vertical_line_of_exponential_transform_determines_real_measure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:48:06.63889+00:00
-- url     : https://prove2.me/submissions/8cf39800-973b-4d38-8fde-21ca28f63915

import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) (c : ℝ)
    (hμ : Integrable (fun x : ℝ => Real.exp (c*x)) μ)
    (hν : Integrable (fun x : ℝ => Real.exp (c*x)) ν)
    (heq : ∀ t : ℝ, complexMGF id μ ((c : ℂ) + t * Complex.I) =
      complexMGF id ν ((c : ℂ) + t * Complex.I)) :
    μ = ν := by
  let d := fun x : ℝ => ENNReal.ofReal (Real.exp (c*x))
  have hd : Measurable d := by fun_prop
  have hd0 (x : ℝ) : d x ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hdT (x : ℝ) : d x < ⊤ := ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure (μ.withDensity d) := isFiniteMeasure_withDensity_ofReal hμ.2
  haveI : IsFiniteMeasure (ν.withDensity d) := isFiniteMeasure_withDensity_ofReal hν.2
  have htilt (ρ : Measure ℝ) (t : ℝ) :
      charFun (ρ.withDensity d) t = complexMGF id ρ ((c : ℂ) + t * Complex.I) := by
    rw [← complexMGF_id_mul_I, complexMGF, complexMGF,
      integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall hdT)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [id_eq,d,ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,
      Complex.ofReal_exp,Complex.ofReal_mul,add_mul,Complex.exp_add]
  have He : μ.withDensity d = ν.withDensity d := by
    apply Measure.ext_of_charFun
    funext t
    rw [htilt,htilt,heq]
  calc
    μ = (μ.withDensity d).withDensity (fun x => (d x)⁻¹) :=
      (withDensity_inv_same hd (.of_forall hd0) (.of_forall fun x => (hdT x).ne)).symm
    _ = (ν.withDensity d).withDensity (fun x => (d x)⁻¹) := by rw [He]
    _ = ν := withDensity_inv_same hd (.of_forall hd0) (.of_forall fun x => (hdT x).ne)
