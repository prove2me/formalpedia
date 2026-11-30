-- Prove2me | solution 1 for HansonWright.integrable_randomQuadraticForm_offDiagonal_of_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:09.041531+00:00
-- url     : https://prove2.me/submissions/d9fb0ecd-193b-449c-abef-14e2035ddfb6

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
import Theorems.hex_d8.hex_3d.Thm_IsSubGaussian_integrable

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
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    Integrable (randomQuadraticForm (offDiagonalMatrix A) X) μ := by
  classical
  have hterm : ∀ i j,
      Integrable (fun ω => offDiagonalMatrix A i j * X i ω * X j ω) μ := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [offDiagonalMatrix]
    · have hmul : Integrable ((X i) * (X j)) μ :=
        (h_indep.indepFun hij).integrable_mul (hX_subG i).integrable
          (hX_subG j).integrable
      convert hmul.const_mul (A i j) using 1
      ext ω
      simp [offDiagonalMatrix, hij]
      ring
  unfold randomQuadraticForm quadraticForm
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hterm i j
end HansonWright
