-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.closure_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:45:57.255762+00:00
-- url     : https://prove2.me/submissions/b7d2e942-840c-4afe-b36a-83088f198ded

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    closure (K : Set E) = (K : Set E) :=
  K.isClosed.closure_eq
end NRR.Geometry.ConvexBody
