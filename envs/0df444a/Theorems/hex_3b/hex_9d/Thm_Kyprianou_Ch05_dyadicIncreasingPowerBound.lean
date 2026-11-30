-- Prove2me | Theorems.hex_3b.hex_9d.Thm_Kyprianou_Ch05_dyadicIncreasingPowerBound
-- name    : Kyprianou.Ch05.dyadicIncreasingPowerBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:01.738845+00:00
-- url     : https://prove2.me/theorems/3b9d60c7-94a9-5c13-8d7a-28298c4ab00e
-- title:
--   Monotonicity and a doubling bound imply a polynomial envelope
-- statement:
--   Monotonicity and a doubling bound imply a polynomial envelope
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.dyadicIncreasingPowerBound
    (F : Real → Real) (A p x y : Real)
    (hA : 0 < A) (hp : 0 ≤ p) (hx : A ≤ x) (hy : 1 ≤ y)
    (hF : ∀ z : Real, A ≤ z → 0 ≤ F z)
    (hm : MonotoneOn F (Ici A))
    (hd : ∀ z : Real, A ≤ z → F (2*z) ≤ (2:Real)^p * F z) :
    F (y*x) ≤ (2*y)^p * F x := by sorry
