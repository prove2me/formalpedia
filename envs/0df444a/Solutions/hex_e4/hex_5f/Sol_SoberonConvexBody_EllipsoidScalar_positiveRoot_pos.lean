-- Prove2me | solution 1 for SoberonConvexBody.EllipsoidScalar.positiveRoot_pos
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:29.188991+00:00
-- url     : https://prove2.me/submissions/9c873563-ba82-47e5-a668-93c0da405e37

import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Mathlib
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
theorem _root_.solution (a b c : Real) (ha : 0 < a) (hc : c < 1) :
    0 < positiveRoot a b c  := by
  unfold SoberonConvexBody.EllipsoidScalar.positiveRoot
  apply div_pos _ ha
  have h1 : 0 < a * (1 - c) := mul_pos ha (by linarith)
  have h2 : |b| < Real.sqrt (b^2 + a*(1-c)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [le_abs_self b]

