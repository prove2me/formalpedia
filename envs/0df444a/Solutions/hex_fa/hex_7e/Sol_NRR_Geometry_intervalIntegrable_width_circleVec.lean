-- Prove2me | solution 1 for NRR.Geometry.intervalIntegrable_width_circleVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:27.676205+00:00
-- url     : https://prove2.me/submissions/c58a450e-e993-4767-9d34-aee4cb87591f

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Theorems.hex_35.hex_c8.Thm_NRR_Geometry_intervalIntegrable_comp_circleVec
import Theorems.hex_12.hex_07.Thm_NRR_Geometry_ConvexBody_continuous_widthFunction


set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory
namespace NRR.Geometry
theorem _root_.solution
    (K : ConvexBody Plane) :
    IntervalIntegrable
      (fun θ : ℝ => ConvexBody.widthFunction K (circleVec θ))
      volume 0 (2 * Real.pi) :=
  intervalIntegrable_comp_circleVec K.continuous_widthFunction
end NRR.Geometry
