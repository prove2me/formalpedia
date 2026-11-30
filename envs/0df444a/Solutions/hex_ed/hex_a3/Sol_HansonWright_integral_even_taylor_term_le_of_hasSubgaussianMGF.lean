-- Prove2me | solution 1 for HansonWright.integral_even_taylor_term_le_of_hasSubgaussianMGF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:24.180355+00:00
-- url     : https://prove2.me/submissions/6ee723e1-2e1e-4708-ada0-c154eb7811b3

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_ba.hex_01.Thm_HansonWright_integral_cosh_mul_le_of_hasSubgaussianMGF
import Theorems.hex_f2.hex_d5.Thm_HansonWright_cosh_taylor_term_le
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (t : ℝ) (m : ℕ) :
    ∫ ω, (t * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ
      ≤ exp ((c : ℝ) * t ^ 2 / 2) := by
  have hint_pos : Integrable (fun ω => exp (t * X ω)) μ :=
    h.integrable_exp_mul t
  have hint_neg : Integrable (fun ω => exp (-(t * X ω))) μ := by
    convert h.integrable_exp_mul (-t) using 1
    ext ω
    ring_nf
  have hterm_int :
      Integrable (fun ω => (t * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) μ := by
    have hpow :
        Integrable (fun ω => (t * X ω) ^ (2 * m)) μ := by
      exact integrable_pow_of_integrable_exp_mul
        (X := fun ω => t * X ω) (t := 1) one_ne_zero
        (by
          convert hint_pos using 1
          ext ω
          ring_nf)
        (by
          convert hint_neg using 1
          ext ω
          ring_nf)
        (2 * m)
    exact hpow.div_const _
  have hcosh_int : Integrable (fun ω => cosh (t * X ω)) μ := by
    have hsum : Integrable (fun ω => exp (t * X ω) + exp (-(t * X ω))) μ :=
      hint_pos.add hint_neg
    convert hsum.div_const 2 using 1
    ext ω
    rw [Real.cosh_eq]
  calc ∫ ω, (t * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ
      ≤ ∫ ω, cosh (t * X ω) ∂μ := by
        exact integral_mono_ae hterm_int hcosh_int
          (ae_of_all _ fun ω => cosh_taylor_term_le (t * X ω) m)
    _ ≤ exp ((c : ℝ) * t ^ 2 / 2) :=
        integral_cosh_mul_le_of_hasSubgaussianMGF h t
end HansonWright
