-- Prove2me | solution 1 for RMT.norm_matrixRowVector_le_matrixOperatorNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:31.317386+00:00
-- url     : https://prove2.me/submissions/3cac8807-2775-4ac0-b890-91987bf65393

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_4f.hex_d3.Thm_RMT_norm_matrixColumnVector_le_matrixOperatorNorm
import Theorems.hex_f1.hex_86.Thm_RMT_matrixOperatorNorm_conjTranspose
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖matrixRowVector A i‖ ≤ matrixOperatorNorm A := by
  calc
    ‖matrixRowVector A i‖ = ‖matrixColumnVector A.conjTranspose i‖ := by
      simp [matrixRowVector, matrixColumnVector]
    _ ≤ matrixOperatorNorm A.conjTranspose :=
      norm_matrixColumnVector_le_matrixOperatorNorm A.conjTranspose i
    _ = matrixOperatorNorm A := matrixOperatorNorm_conjTranspose A
end RMT
