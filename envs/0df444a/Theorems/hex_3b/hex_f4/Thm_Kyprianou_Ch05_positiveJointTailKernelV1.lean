-- Prove2me | Theorems.hex_3b.hex_f4.Thm_Kyprianou_Ch05_positiveJointTailKernelV1
-- name    : Kyprianou.Ch05.positiveJointTailKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:23:52.344236+00:00
-- url     : https://prove2.me/theorems/3bf43be7-ca1a-53ea-9540-671218aab65a
-- title:
--   Positive joint tail kernel in reflected potential coordinates
-- statement:
--   The strict positive overshoot tail and undershoot tail joint kernel equals the reflected potential integral of the cutoff Levy tail.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positiveJointTailKernelV1
    (U Pi : Measure Real) (x a b : Real) (ha : 0 < a) :
    jumpPotentialKernel U Pi x (Ioi a) (Ioi b ∩ Icc 0 x) =
      ∫⁻ v in Icc 0 x, (if b < x-v then Pi (Ioi (a+x-v)) else 0) ∂U := by sorry
