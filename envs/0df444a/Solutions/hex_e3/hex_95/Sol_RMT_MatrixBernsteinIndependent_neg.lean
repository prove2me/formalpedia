-- Prove2me | solution 1 for RMT.MatrixBernsteinIndependent.neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:36:59.218818+00:00
-- url     : https://prove2.me/submissions/1dd1ceb5-2a7d-4fe8-8128-a14802da4a8f

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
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
namespace RMT
namespace MatrixBernsteinIndependent
theorem _root_.solution {n N : ℕ}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure Ω}
    (hX : MatrixBernsteinIndependent X μ) :
    MatrixBernsteinIndependent (fun i ω => -X i ω) μ := by
  unfold MatrixBernsteinIndependent at hX ⊢
  simpa [Function.comp_def] using
    hX.comp (fun _ A => -A) (fun _ => continuous_neg.borel_measurable)
end MatrixBernsteinIndependent
end RMT
