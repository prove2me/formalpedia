-- Prove2me | solution 1 for NRR.ConvexSubbody.isCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:58:14.913954+00:00
-- url     : https://prove2.me/submissions/0b22f376-12a8-433b-a9c6-f2b045f79fb0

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
    IsCompact (C.body : Set Plane) :=
  C.body.isCompact'
end NRR.ConvexSubbody
