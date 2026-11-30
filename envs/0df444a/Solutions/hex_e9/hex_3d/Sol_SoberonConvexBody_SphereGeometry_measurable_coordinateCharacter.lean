-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.measurable_coordinateCharacter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:32.331935+00:00
-- url     : https://prove2.me/submissions/e8e7b801-9364-4323-b71f-b5ed5af4e30f

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) :
    Measurable (coordinateCharacter I) := by
  unfold coordinateCharacter closedSign
  apply Finset.measurable_prod
  intro i _
  apply Measurable.ite
  · exact measurableSet_le measurable_const (Continuous.measurable (by fun_prop))
  · exact measurable_const
  · exact measurable_const
end SoberonConvexBody.SphereGeometry
