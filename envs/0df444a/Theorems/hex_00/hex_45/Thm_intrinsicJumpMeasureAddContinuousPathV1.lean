-- Prove2me | Theorems.hex_00.hex_45.Thm_intrinsicJumpMeasureAddContinuousPathV1
-- name    : intrinsicJumpMeasureAddContinuousPathV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:00:39.416147+00:00
-- url     : https://prove2.me/theorems/00452059-d6fa-5644-984e-be314f342980
-- title:
--   Adding a continuous path does not alter the intrinsic jump measure
-- statement:
--   The intrinsic marked jump measure of a càdlàg path is unchanged by addition of a continuous path. The zero-time left-limit convention agrees with the path values.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Theorems.hex_a5.hex_83.Thm_Kyprianou_Ch02_cadlagJumpOfAddContinuousV1
open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

theorem intrinsicJumpMeasureAddContinuousPathV1
    (f g : NNReal → ℝ) (hf : ProbabilityTheory.IsCadlag f) (hg : Continuous g)
    (h0 : Function.leftLim f 0 = f 0)
    (h0' : Function.leftLim (fun t => f t + g t) 0 = f 0 + g 0) :
    Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t + g t)
      (fun t (_ : Unit) => Function.leftLim (fun u => f u + g u) t) () =
    Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t)
      (fun t (_ : Unit) => Function.leftLim f t) () := by sorry
