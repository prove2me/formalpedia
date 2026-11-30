-- Prove2me | solution 1 for RMT.randomVector_norm_sq_eq_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:29:19.536077+00:00
-- url     : https://prove2.me/submissions/6a3c6e37-ca5f-43c3-93bd-c909fcee3d54

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    ‖HansonWright.randomVector X ω‖ ^ 2 = ∑ i, X i ω ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl
end RMT
