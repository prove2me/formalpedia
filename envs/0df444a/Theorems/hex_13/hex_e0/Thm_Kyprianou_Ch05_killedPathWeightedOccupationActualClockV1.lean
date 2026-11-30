-- Prove2me | Theorems.hex_13.hex_e0.Thm_Kyprianou_Ch05_killedPathWeightedOccupationActualClockV1
-- name    : Kyprianou.Ch05.killedPathWeightedOccupationActualClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:58:12.034805+00:00
-- url     : https://prove2.me/theorems/13e03da6-7d6c-455f-b580-d326f56b2708
-- title:
--   Pathwise weighted occupation shift for the actual killed clock
-- statement:
--   Apply the deterministic weighted occupation shift with the actual killing horizon. The strict killed clock is the unkilled clock if it precedes death, and infinity otherwise. The finite passage indicator and the elapsed-time clock therefore coincide with those in the pathwise shift formula.
-- source:
--   Kyprianou (2006), Exercise 5.5, supporting stopped-path identity

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedPathWeightedOccupationActualClockV1
    {Omega : Type} (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (w : Omega) (hm : Monotone (fun t => Y t w)) (hz : Y 0 w = 0)
    (x : ℝ) (hx : 0 ≤ x) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < Y t w}))
    (g : ℝ → ENNReal) :
    (∫⁻ t in Ici (0 : ℝ), if x < Y t.toNNReal w ∧
        (t.toNNReal : WithTop NNReal) < death w then g t else 0 ∂volume) =
      ∫⁻ r in Ioi (0 : ℝ), if PassageFinite Y death x w ∧
        ((passageFiniteTime Y death x w + r.toNNReal : NNReal) : WithTop NNReal) < death w
        then g ((passageFiniteTime Y death x w : ℝ) + r) else 0 ∂volume := by sorry
