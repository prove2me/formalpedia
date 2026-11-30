-- Prove2me | solution 1 for SoberonConvexBody.BallLocalization.momentMinimum_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:22.837637+00:00
-- url     : https://prove2.me/submissions/63d073a7-40ce-4ef5-8de8-bfd85fa17ed4

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Theorems.hex_7e.hex_55.Thm_SoberonConvexBody_SphereGeometry_coordinateMoment_pos


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness
namespace SoberonConvexBody.BallLocalization
theorem _root_.solution : 0 < momentMinimum := by
  apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
  intro I _
  exact coordinateMoment_pos I
end SoberonConvexBody.BallLocalization
