-- Prove2me | solution 2 for contourIntegral_circleMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:51:36.71136+00:00
-- url     : https://prove2.me/submissions/2b47f270-a249-4b9a-9be6-9997df135800

import Mathlib.MeasureTheory.Integral.CircleIntegral
import Definitions.hex_c9.hex_c3.Def_Operator_Crouzeix_ContourIntegral
set_option autoImplicit false
open scoped Real Interval
open MeasureTheory Set
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem solution (f : ℂ → F) (c : ℂ) (R : ℝ) :
    contourIntegral f (circleMap c R) = circleIntegral f c R := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
