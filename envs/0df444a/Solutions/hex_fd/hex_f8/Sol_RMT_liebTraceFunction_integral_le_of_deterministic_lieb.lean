-- Prove2me | solution 1 for RMT.liebTraceFunction_integral_le_of_deterministic_lieb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:54.192159+00:00
-- url     : https://prove2.me/submissions/cdd8c1fb-edd1-4e05-a095-9bbb36339a53

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Theorems.hex_4f.hex_d1.Thm_RMT_concaveOn_integral_le_of_continuousWithinAt
import Theorems.hex_b8.hex_62.Thm_RMT_ae_exp_mem_positiveDefiniteSymmetricMatrices
import Theorems.hex_7a.hex_d1.Thm_RMT_integral_exp_mem_positiveDefiniteSymmetricMatrices
import Theorems.hex_a6.hex_5b.Thm_RMT_ae_liebTraceFunction_exp_eq
import Theorems.hex_d5.hex_4d.Thm_Matrix_continuousWithinAt_liebTraceFunction
import Theorems.hex_e5.hex_ab.Thm_Matrix_lieb_inequality_hdp_5_4_8
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


section
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
namespace RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
@[simp] private theorem matrixEntryLinearMap_apply (i j : n) (M : Matrix n n ℝ) :
    matrixEntryLinearMap i j M = M i j := rfl
variable [Fintype n]
variable [DecidableEq n]
end RMT
end
end

set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]
variable [DecidableEq n]
namespace RMT
theorem _root_.solution
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ)
    (hH : H.IsHermitian)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_trace_integrable : Integrable (fun ω => Matrix.trace (exp (H + Z ω))) μ)
    (h_exp_integrable : Integrable (fun ω => exp (Z ω)) μ) :
    ∫ ω, Matrix.liebTraceFunction H (exp (Z ω)) ∂μ ≤
      Matrix.liebTraceFunction H (∫ ω, exp (Z ω) ∂μ) := by
  have hmean_mem :
      (∫ ω, exp (Z ω) ∂μ) ∈ Matrix.positiveDefiniteSymmetricMatrices n :=
    integral_exp_mem_positiveDefiniteSymmetricMatrices hZ_symm h_exp_integrable
  have hcont : ContinuousWithinAt (Matrix.liebTraceFunction H)
      (Matrix.positiveDefiniteSymmetricMatrices n) (∫ ω, exp (Z ω) ∂μ) :=
    Matrix.continuousWithinAt_liebTraceFunction H hmean_mem
  have h_lieb_int :
      Integrable (fun ω => Matrix.liebTraceFunction H (exp (Z ω))) μ :=
    Integrable.congr h_trace_integrable
      ((ae_liebTraceFunction_exp_eq H hZ_symm).mono fun _ hω => hω.symm)
  exact concaveOn_integral_le_of_continuousWithinAt
    (Matrix.lieb_inequality_hdp_5_4_8 H hH) hcont
    (ae_exp_mem_positiveDefiniteSymmetricMatrices hZ_symm)
    h_exp_integrable (by simpa [Function.comp_def] using h_lieb_int)
end RMT
