-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.choose_interior_point_mem_interior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:03:03.691071+00:00
-- url     : https://prove2.me/submissions/ccdd2f9b-fb69-4420-9d17-eb3c92354829

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    K.choose_interior_point ∈ interior (K : Set E) :=
  K.exists_interior_point.choose_spec
end NRR.Geometry.ConvexBody
