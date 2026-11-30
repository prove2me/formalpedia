-- Prove2me | Theorems.hex_2b.hex_3f.Thm_Kyprianou_Ch05_positiveJointTailRenewalLimitV1
-- name    : Kyprianou.Ch05.positiveJointTailRenewalLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:54:57.985138+00:00
-- url     : https://prove2.me/theorems/2b3f49d1-f25b-4cbc-ada2-ea93505e4364
-- title:
--   Positive joint-tail convergence from Blackwell renewal limits
-- statement:
--   The positive joint-tail jump potential converges to the integrated shifted Levy tail divided by the finite mean.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveJointTailRenewalLimitV1
    (V Pi : Measure Real) (mu a b : Real) (hmu : 0 < mu) (ha : 0 < a) (hb : 0 ≤ b)
    (hfinite : ∀ x : Real, V (Icc 0 x) ≠ ⊤)
    (hBlackwell : ∀ r : Real, 0 < r →
      Tendsto (fun x : Real => (V (Ioc x (x+r))).toReal) atTop (nhds (r/mu)))
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) ≠ ⊤)
    (hi : IntegrableOn (fun t : Real => (Pi (Ioi t)).toReal) (Ici 0)) :
    Tendsto (fun x : Real =>
      (jumpPotentialKernel V Pi x (Ioi a) (Ioi b ∩ Icc 0 x)).toReal) atTop
      (nhds ((∫ t in Ici 0, (if b < t then (Pi (Ioi (a+t))).toReal else 0) ∂volume) / mu)) := by sorry
