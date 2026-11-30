-- Prove2me | solution 1 for RMT.inner_matrix_eq_sum_entries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:49.139158+00:00
-- url     : https://prove2.me/submissions/510ce82d-800b-41c0-a58e-12af46299f61

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_db.hex_68.Thm_RMT_inner_randomMatrix_eq_sum_entries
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
    (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (A.toEuclideanLin x) y =
      ∑ p : Fin m × Fin n, (x p.2 * y p.1) * A p.1 p.2 := by
  let Aconst : Fin m → Fin n → Unit → ℝ := fun i j _ => A i j
  have h := inner_randomMatrix_eq_sum_entries (Ω := Unit) Aconst () x y
  have hAconst : randomMatrix Aconst () = A := by
    ext i j
    rfl
  simpa [Aconst, hAconst] using h
end RMT
