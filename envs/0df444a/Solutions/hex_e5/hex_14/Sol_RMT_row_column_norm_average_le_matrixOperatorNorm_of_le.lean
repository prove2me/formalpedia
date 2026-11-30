-- Prove2me | solution 1 for RMT.row_column_norm_average_le_matrixOperatorNorm_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:37.175154+00:00
-- url     : https://prove2.me/submissions/77f402b9-a1bc-4f20-a866-7942c82ba15f

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_35.hex_a0.Thm_RMT_avg_row_column_norm_le_matrixOperatorNorm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) {r c : ℝ}
    (hrow : r ≤ ‖matrixRowVector A i‖) (hcol : c ≤ ‖matrixColumnVector A j‖) :
    (r + c) / 2 ≤ matrixOperatorNorm A := by
  have hdet := avg_row_column_norm_le_matrixOperatorNorm A i j
  linarith
end RMT
