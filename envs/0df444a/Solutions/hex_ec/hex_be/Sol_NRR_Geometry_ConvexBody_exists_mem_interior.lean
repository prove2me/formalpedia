-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.exists_mem_interior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:38.753429+00:00
-- url     : https://prove2.me/submissions/046e048e-0e62-4706-81bb-65f6adbf4725

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    ∃ x : E, x ∈ interior (K : Set E) :=
  K.interior_nonempty
end NRR.Geometry.ConvexBody
