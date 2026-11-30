-- Prove2me | solution 1 for SoberonConvexBody.Tensors.QuantitativeFrame.inner_normalize_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:32.757109+00:00
-- url     : https://prove2.me/submissions/e5ebf31f-9162-42b0-948e-4ab7fb97264c

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (v w : E4) (h : inner Real v w = 0) :
    inner Real (normalize v) w = 0  := by
  unfold SoberonConvexBody.Tensors.QuantitativeFrame.normalize
  rw [real_inner_smul_left, h, mul_zero]

