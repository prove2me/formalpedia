-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.lowerCut_boundary_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:40.670923+00:00
-- url     : https://prove2.me/submissions/722c4d3e-3e05-4300-9c1d-8e1653a8896b

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
import Theorems.hex_09.hex_5d.Thm_NRR_Halfspace_hyperplane_null


set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody Plane) {u : Plane} (hu : u ≠ 0) (c : ℝ) :
    volume ((K : Set Plane) ∩ {x : Plane | ⟪u, x⟫ = c}) = 0 :=
  measure_mono_null Set.inter_subset_right (NRR.Halfspace.hyperplane_null hu c)
end NRR.Geometry.ConvexBody
