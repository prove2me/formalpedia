-- Prove2me | Theorems.hex_2b.hex_9f.Thm_Kyprianou_Ch06_maximumConstantInsideClockPlateau
-- name    : Kyprianou.Ch06.maximumConstantInsideClockPlateau
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:10:19.673288+00:00
-- url     : https://prove2.me/theorems/2b9fee1f-2264-483c-a34b-0af015c5b9d5
-- title:
--   Running maximum is constant inside a local-time plateau
-- statement:
--   The local-time support identity precludes an increase of the running maximum inside a constant-clock interval.
-- source:
--   Kyprianou (2006), Chapter 6, ladder processes and Exercise 6.6/6.7.

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem maximumConstantInsideClockPlateau {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hsupp : HasLocalTimeSupportAtMaximum X L w)
    (a t u : NNReal) (hat : a ≤ t) (htu : t < u)
    (hL : L a w = L u w) :
    runningMaximum X t w = runningMaximum X a w := by
  sorry
end Kyprianou.Ch06
