-- Prove2me | solution 1 for NRR.BodySpace.parentAt_body_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:44:26.157462+00:00
-- url     : https://prove2.me/submissions/88f28fad-8001-4818-9fe9-d07516c76b88

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody

set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace
namespace NRR.BodySpace
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) {A : ℝ} (hAK : A ≤ K.area) :
    ((parentAt K hAK).body : Set Plane) = (K : Set Plane) :=
  rfl
end NRR.BodySpace
