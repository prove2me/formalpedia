-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.interior_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:31:58.996853+00:00
-- url     : https://prove2.me/submissions/1366da32-52b5-41e0-9900-acf4b18fc99d

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    interior (K : Set E) ⊆ (K : Set E) :=
  _root_.interior_subset
end NRR.Geometry.ConvexBody
