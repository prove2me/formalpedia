-- Prove2me | Theorems.hex_12.hex_bc.Thm_Kyprianou_Ch05_densityInfinityNormaliserLower
-- name    : Kyprianou.Ch05.densityInfinityNormaliserLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:24:58.381114+00:00
-- url     : https://prove2.me/theorems/12bccfdd-2350-4a61-8d6d-1e32ce182482
-- title:
--   Convert a fixed-threshold dyadic lower bound into polynomial growth of the density normaliser.
-- statement:
--   Convert a fixed-threshold dyadic lower bound into polynomial growth of the density normaliser.
-- source:
--   Kyprianou (2006), Chapter 5, monotone density theorem

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Filter Set
set_option autoImplicit false

theorem Kyprianou.Ch05.densityInfinityNormaliserLower (u : Real → Real) (A q x : Real)
    (hA : 0 < A) (hq : 0 ≤ q) (hx : A ≤ x) (hu : 0 < u A)
    (hb : u A ≤ (2/(A/x))^q*u x) :
    u A/(2/A)^q*x^(1-q) ≤ x*u x := by sorry
