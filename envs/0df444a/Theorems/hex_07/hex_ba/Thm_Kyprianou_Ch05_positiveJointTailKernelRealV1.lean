-- Prove2me | Theorems.hex_07.hex_ba.Thm_Kyprianou_Ch05_positiveJointTailKernelRealV1
-- name    : Kyprianou.Ch05.positiveJointTailKernelRealV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:40:03.910799+00:00
-- url     : https://prove2.me/theorems/07baeefc-532e-571b-8427-24a06fecb208
-- title:
--   Real integral representation of positive joint tail
-- statement:
--   Convert the positive joint-tail kernel to a real integral of the finite shifted Levy tail.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveJointTailKernelRealV1
    (U Pi : Measure Real) (x a b : Real) (ha : 0 < a) (hb : 0 ≤ b)
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) ≠ ⊤) :
    (jumpPotentialKernel U Pi x (Ioi a) (Ioi b ∩ Icc 0 x)).toReal =
      ∫ v in Icc 0 x, (if b < x-v then (Pi (Ioi (a+x-v))).toReal else 0) ∂U := by sorry
