-- Prove2me | solution 1 for RMT.matrix_norm_ge_imp_largestEigenvalue_or_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:02.768991+00:00
-- url     : https://prove2.me/submissions/df30bda2-5739-4c30-83a1-a466d6b9ea6e

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_e4.hex_c8.Thm_RMT_matrix_norm_le_max_largestEigenvalue_neg

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {t : ℝ}
    (hAt : ‖A‖ ≥ t) :
    matrixLargestEigenvalue hn A ≥ t ∨ matrixLargestEigenvalue hn (-A) ≥ t := by
  have htmax : t ≤ max (matrixLargestEigenvalue hn A) (matrixLargestEigenvalue hn (-A)) :=
    hAt.trans (matrix_norm_le_max_largestEigenvalue_neg hn hA)
  exact le_max_iff.mp htmax
end RMT
