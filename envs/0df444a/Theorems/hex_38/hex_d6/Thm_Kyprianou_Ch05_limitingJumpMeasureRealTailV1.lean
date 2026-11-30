-- Prove2me | Theorems.hex_38.hex_d6.Thm_Kyprianou_Ch05_limitingJumpMeasureRealTailV1
-- name    : Kyprianou.Ch05.limitingJumpMeasureRealTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:39:28.794552+00:00
-- url     : https://prove2.me/theorems/38d69b2b-2274-552e-9abe-c57a417345dc
-- title:
--   Real joint tails of the limiting jump measure
-- statement:
--   The real-valued mass of a positive joint tail of the jump pushforward equals the integral of the corresponding real Levy tail.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.limitingJumpMeasureRealTailV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (a b : Real) (ha : 0 < a) (hb : 0 ≤ b)
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) < ⊤) :
    ((Measure.map (fun p : Real × Real => (p.2-p.1,p.1))
      ((volume.prod Pi).restrict {p : Real × Real | 0 < p.1 ∧ p.1 < p.2}))
      (Ioi a ×ˢ Ioi b)).toReal =
      ∫ y in Ici (0 : Real), (if b < y then (Pi (Ioi (a+y))).toReal else 0) ∂volume := by sorry
