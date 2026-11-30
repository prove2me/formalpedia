-- Prove2me | Theorems.hex_19.hex_18.Thm_Kyprianou_Ch05_creepingWindowAverageFromDensityV1
-- name    : Kyprianou.Ch05.creepingWindowAverageFromDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:37:38.191831+00:00
-- url     : https://prove2.me/theorems/19186f3e-4189-4615-b950-4b11a0eea105
-- title:
--   Creeping window integral from the occupation density identity
-- statement:
--   Under the creeping occupation density identity, the integral of the nonnegative creeping probability over a positive-level window is the drift times the real potential mass of the window.
-- source:
--   Kyprianou (2006), Theorem 5.7 and Theorem 5.9

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingWindowAverageFromDensityV1
    (p : Real → Real) (V : Measure Real) (d : Real)
    (hd : 0 ≤ d) (hp : ∀ t : Real, 0 < t → 0 ≤ p t)
    (hm : ∀ x r : Real, 0 < x → 0 < r →
      AEStronglyMeasurable p (volume.restrict (Ioc x (x+r))))
    (hId : ((volume : Measure Real).restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (p t)) = ENNReal.ofReal d • V.restrict (Ioi 0))
    (x r : Real) (hx : 0 < x) (hr : 0 < r) :
    (∫ t in x..(x+r), p t) = d * (V (Ioc x (x+r))).toReal := by sorry
