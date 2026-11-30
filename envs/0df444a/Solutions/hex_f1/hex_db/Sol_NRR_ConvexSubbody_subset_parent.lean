-- Prove2me | solution 1 for NRR.ConvexSubbody.subset_parent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:15:05.390824+00:00
-- url     : https://prove2.me/submissions/843afca4-3d6f-4ff7-9328-106fa7d5f5b3

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic

set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) :
    (C.body : Set Plane) ⊆ (K : Set Plane) :=
  C.2
end NRR.ConvexSubbody
