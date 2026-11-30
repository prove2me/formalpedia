-- Prove2me | solution 1 for RMT.matrixBernstein_scalar_mgfRate_envelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:56.534973+00:00
-- url     : https://prove2.me/submissions/095afc62-9bb8-48ab-a74e-c54046d421af

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_12.hex_31.Thm_RMT_real_exp_le_bernstein_quadratic_of_abs_lt_three
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {K l x : ℝ}
    (hden : 0 < 1 - |l| * K / 3) (hx : |x| ≤ K) :
    Real.exp (l * x) ≤ 1 + l * x + matrixBernsteinMgfRate K l * x ^ 2 := by
  have h_abs_lx_le : |l * x| ≤ |l| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg l)
  have h_lK_lt : |l| * K < 3 := by nlinarith
  have hlocal_lt : |l * x| < 3 := h_abs_lx_le.trans_lt h_lK_lt
  have hbase := real_exp_le_bernstein_quadratic_of_abs_lt_three hlocal_lt
  have hlocal_den_pos : 0 < 1 - |l * x| / 3 := by nlinarith
  have hden_le : 1 - |l| * K / 3 ≤ 1 - |l * x| / 3 := by nlinarith
  have hnum_nonneg : 0 ≤ (l * x) ^ 2 / 2 :=
    div_nonneg (sq_nonneg _) (by norm_num)
  have hquad_le :
      ((l * x) ^ 2 / 2) / (1 - |l * x| / 3) ≤
        ((l * x) ^ 2 / 2) / (1 - |l| * K / 3) :=
    div_le_div_of_nonneg_left hnum_nonneg hden hden_le
  have hquad_eq :
      ((l * x) ^ 2 / 2) / (1 - |l| * K / 3) =
        matrixBernsteinMgfRate K l * x ^ 2 := by
    simp [matrixBernsteinMgfRate]
    ring
  nlinarith
end RMT
