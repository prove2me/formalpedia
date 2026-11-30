-- Prove2me | Theorems.hex_43.hex_46.Thm_Kyprianou_Ch05_genericWholePathLawEqV1
-- name    : Kyprianou.Ch05.genericWholePathLawEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:01:07.594816+00:00
-- url     : https://prove2.me/theorems/4346a8e2-1b86-48f4-bb17-23eb44d87dad
-- title:
--   genericWholePathLawEqV1
-- statement:
--   Equality of every finite coordinate law implies equality of the entire path laws.
-- source:
--   Kyprianou (2006), Exercise 5.4, joint Levy process path-law identification.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.genericWholePathLawEqV1
    {E I Omega Lambda : Type} [MeasurableSpace E] [MeasurableSpace Omega]
    [MeasurableSpace Lambda] (P : Measure Omega) (Q : Measure Lambda)
    (Y : Omega → I → E) (Z : Lambda → I → E)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z Q) (hP : P univ ≠ ⊤)
    (hFinite : ∀ J : Finset I,
      P.map (fun w => fun j : J => Y w j.1) = Q.map (fun w => fun j : J => Z w j.1)) :
    P.map Y = Q.map Z := by sorry
