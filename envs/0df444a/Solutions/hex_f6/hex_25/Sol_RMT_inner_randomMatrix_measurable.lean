-- Prove2me | solution 1 for RMT.inner_randomMatrix_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:52.524159+00:00
-- url     : https://prove2.me/submissions/f80ca553-c666-4379-909f-7612d6a454f1

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_db.hex_68.Thm_RMT_inner_randomMatrix_eq_sum_entries

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} (hA_meas : ∀ i j, Measurable (A i j))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Measurable fun ω => inner ℝ ((randomMatrix A ω).toEuclideanLin x) y := by
  have hsum :
      Measurable fun ω => ∑ p : Fin m × Fin n, (x p.2 * y p.1) * A p.1 p.2 ω := by
    apply Finset.measurable_sum
    intro p _
    exact (hA_meas p.1 p.2).const_mul _
  convert hsum using 1
  funext ω
  exact inner_randomMatrix_eq_sum_entries A ω x y
end RMT
