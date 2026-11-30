-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.toMathlib_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:55:47.372459+00:00
-- url     : https://prove2.me/submissions/9e0e51e5-c59f-4ae9-9cb1-7db6925848a7

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody

set_option autoImplicit true
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : NRR.Geometry.ConvexBody E) :
    ((K.toMathlib : _root_.ConvexBody E) : Set E) = (K : Set E) :=
  rfl
end NRR.Geometry.ConvexBody
