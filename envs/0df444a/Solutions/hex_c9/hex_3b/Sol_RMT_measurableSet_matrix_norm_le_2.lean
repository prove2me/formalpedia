-- Prove2me | solution 2 for RMT.measurableSet_matrix_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:13:54.420152+00:00
-- url     : https://prove2.me/submissions/90e2892b-e769-4dc3-b63b-5ad4d4be9fb1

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
theorem solution {n : ℕ} {K : ℝ} :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | ‖A‖ ≤ K} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
