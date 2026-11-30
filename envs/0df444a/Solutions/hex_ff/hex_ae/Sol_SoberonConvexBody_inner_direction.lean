-- Prove2me | solution 1 for SoberonConvexBody.inner_direction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:53.200656+00:00
-- url     : https://prove2.me/submissions/727425a2-b77a-4096-97dd-569a949894d5

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution {x : E4} (hx : x ≠ 0) :
    inner ℝ x (direction x) = ‖x‖ := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hnorm]
end SoberonConvexBody
