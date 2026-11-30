-- Prove2me | solution 1 for RMT.matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:39.840087+00:00
-- url     : https://prove2.me/submissions/1a18087a-e2f2-4017-aaf3-84befa14967a

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_d7.hex_3e.Thm_RMT_matrix_norm_ge_imp_largestEigenvalue_or_neg

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hXsum : ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian) :
    matrixBernsteinNormEventAESubsetUpperLower μ hn X := by
  intro t _ht
  filter_upwards [hXsum] with ω hω hnorm
  exact matrix_norm_ge_imp_largestEigenvalue_or_neg hn hω hnorm
end RMT
