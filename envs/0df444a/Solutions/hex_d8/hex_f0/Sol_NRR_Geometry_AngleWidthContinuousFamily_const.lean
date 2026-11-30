-- Prove2me | solution 1 for NRR.Geometry.AngleWidthContinuousFamily.const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:12:14.56092+00:00
-- url     : https://prove2.me/submissions/329cf04d-39af-48db-b318-99703d9a9860

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Theorems.hex_12.hex_07.Thm_NRR_Geometry_ConvexBody_continuous_widthFunction
import Theorems.hex_93.hex_a7.Thm_NRR_Geometry_continuous_circleVec


set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry
namespace AngleWidthContinuousFamily
theorem _root_.solution (K : ConvexBody Plane) :
    AngleWidthContinuousFamily (fun _ : α => K) :=
  (K.continuous_widthFunction.comp continuous_circleVec).comp continuous_snd
end AngleWidthContinuousFamily
end NRR.Geometry
