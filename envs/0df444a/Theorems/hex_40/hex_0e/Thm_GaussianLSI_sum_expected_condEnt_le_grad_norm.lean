-- Prove2me | Theorems.hex_40.hex_0e.Thm_GaussianLSI_sum_expected_condEnt_le_grad_norm
-- name    : GaussianLSI.sum_expected_condEnt_le_grad_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:08.723626+00:00
-- url     : https://prove2.me/theorems/400ef90e-6b38-591e-a84c-75ba67665829
-- title:
--   Gaussian LSI: sum expected cond Ent le grad norm
-- statement:
--   Sum of expected conditional entropies bounded by `2∫‖∇g‖²`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L249-L457
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L249-L457

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI

theorem GaussianLSI.sum_expected_condEnt_le_grad_norm (n : ℕ) (g : (Fin n → ℝ) → ℝ)
    (hg : MemW12GaussianPi n g (GaussianMeasure.stdGaussianPi n))
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : ∀ i, Continuous (fun x => partialDeriv i g x))
    (hg_log_int : Integrable (fun x => (g x)^2 * log ((g x)^2)) (GaussianMeasure.stdGaussianPi n)) :
    ∑ i : Fin n,
        ∫ x, SubAddEnt.condEntExceptCoord (μs := fun _ : Fin n => gaussianReal 0 1) i
          (fun z => (g z)^2) x ∂(GaussianMeasure.stdGaussianPi n) ≤
      2 * ∫ x, gradNormSq n g x ∂(GaussianMeasure.stdGaussianPi n) := by sorry
