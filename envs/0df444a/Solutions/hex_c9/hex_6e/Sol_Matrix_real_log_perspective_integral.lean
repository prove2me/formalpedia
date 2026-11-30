-- Prove2me | solution 1 for Matrix.real_log_perspective_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:35.356466+00:00
-- url     : https://prove2.me/submissions/5d9fe43d-2dc4-424a-99c9-1866efa9eb61

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


attribute [local simp] Matrix.traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply

set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), ((x - 1) ^ 2 * t) / ((x + t) * (1 + t) ^ 2) =
      x * Real.log x - x + 1 := by
  let F : ℝ → ℝ :=
    ((fun t : ℝ => -x * Real.log (x + t)) + fun t => x * Real.log (1 + t)) +
      fun t => (x - 1) * (1 + t)⁻¹
  let f : ℝ → ℝ :=
    fun t => ((x - 1) ^ 2 * t) / ((x + t) * (1 + t) ^ 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hxt_pos : 0 < x + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hxt : x + t ≠ 0 := hxt_pos.ne'
    have h1t : 1 + t ≠ 0 := h1t_pos.ne'
    have hlogx : HasDerivAt (fun y : ℝ => Real.log (x + y)) (1 / (x + t)) t := by
      have hbase : HasDerivAt (fun y : ℝ => x + y) 1 t :=
        (hasDerivAt_id t).const_add x
      simpa [one_div] using hbase.log hxt
    have hlog1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t := by
      have hbase : HasDerivAt (fun y : ℝ => 1 + y) 1 t :=
        (hasDerivAt_id t).const_add 1
      simpa [one_div] using hbase.log h1t
    have hinv1 : HasDerivAt (fun y : ℝ => (x - 1) * (1 + y)⁻¹)
        ((x - 1) * (-1 / (1 + t) ^ 2)) t := by
      have hbase : HasDerivAt (fun y : ℝ => 1 + y) 1 t :=
        (hasDerivAt_id t).const_add 1
      simpa using (hbase.inv h1t).const_mul (x - 1)
    have hraw : HasDerivAt F
        ((-x) * (1 / (x + t)) + x * (1 / (1 + t)) +
          ((x - 1) * (-1 / (1 + t) ^ 2))) t := by
      simpa [F] using ((hlogx.const_mul (-x)).add (hlog1.const_mul x)).add hinv1
    convert hraw using 1
    change
      ((x - 1) ^ 2 * t) / ((x + t) * (1 + t) ^ 2) =
        -x * (1 / (x + t)) + x * (1 / (1 + t)) +
          (x - 1) * (-1 / (1 + t) ^ 2)
    field_simp [hxt, h1t]
    ring
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hden_pos : 0 < (x + t) * (1 + t) ^ 2 := by positivity
    exact div_nonneg (mul_nonneg (sq_nonneg _) ht0) hden_pos.le
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hlog_ratio :
        Tendsto (fun t : ℝ => Real.log ((1 + t) / (x + t))) atTop (𝓝 0) := by
      have hratio :
          Tendsto (fun t : ℝ => (1 + t) / (x + t)) atTop (𝓝 1) := by
        have hden_atTop : Tendsto (fun t : ℝ => x + t) atTop atTop :=
          tendsto_atTop_add_const_left atTop x tendsto_id
        have hsmall :
            Tendsto (fun t : ℝ => (1 - x) / (x + t)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun t : ℝ => (x + t)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp hden_atTop
          simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hinv :
            Tendsto (fun t : ℝ => (1 - x) * (x + t)⁻¹) atTop (𝓝 ((1 - x) * 0)))
        have hsum : Tendsto (fun t : ℝ => 1 + (1 - x) / (x + t)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hsmall
        refine hsum.congr' ?_
        filter_upwards [Ioi_mem_atTop (-x)] with t ht
        have ht' : -x < t := ht
        have hxt : x + t ≠ 0 := by linarith
        field_simp [hxt]
        ring
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
    have hmain :
        Tendsto (fun t : ℝ => x * Real.log ((1 + t) / (x + t))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hlog_ratio
    have htail : Tendsto (fun t : ℝ => (x - 1) * (1 + t)⁻¹) atTop (𝓝 0) := by
      have hden : Tendsto (fun t : ℝ => (1 + t)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
      have hinv : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hden
      simpa using (tendsto_const_nhds.mul hinv :
        Tendsto (fun t : ℝ => (x - 1) * (1 + t)⁻¹) atTop (𝓝 ((x - 1) * 0)))
    have hF_eq :
        (fun t => F t) =ᶠ[atTop]
          fun t => x * Real.log ((1 + t) / (x + t)) + (x - 1) * (1 + t)⁻¹ := by
      filter_upwards [Ioi_mem_atTop (max 0 (-x))] with t ht
      have hxt_pos : 0 < x + t := by
        have ht' : -x < t := lt_of_le_of_lt (le_max_right 0 (-x)) ht
        linarith
      have h1t_pos : 0 < 1 + t := by
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left 0 (-x)) ht
        linarith
      simp [F]
      rw [Real.log_div h1t_pos.ne' hxt_pos.ne']
      ring
    simpa using (hmain.add htail).congr' hF_eq.symm
  have hInt := integral_Ioi_of_hasDerivAt_of_nonneg'
      (a := (0 : ℝ)) (g := F) (g' := f) (l := 0) hderiv hnonneg hlim
  calc
    ∫ t in Set.Ioi (0 : ℝ), ((x - 1) ^ 2 * t) / ((x + t) * (1 + t) ^ 2)
        = ∫ t in Set.Ioi (0 : ℝ), f t := rfl
    _ = 0 - F 0 := hInt
    _ = x * Real.log x - x + 1 := by
      simp [F, Real.log_one]
      ring
end Matrix
