-- Prove2me | solution 1 for RMT.measurableSet_matrix_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:30.698801+00:00
-- url     : https://prove2.me/submissions/cfe1c136-b635-44ab-ae0a-31f8fcb24e32

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n : ℕ} {K : ℝ} :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | ‖A‖ ≤ K} :=
  (isClosed_le continuous_norm continuous_const).measurableSet
end RMT
