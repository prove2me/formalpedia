-- Prove2me | Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
-- name    : strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:05:30.336146+00:00
-- url     : https://prove2.me/theorems/0a7796bb-06c3-5a4a-ad8d-3f6251a885a9
-- title:
--   Positive overshoot singles out the first strict upcrossing
-- statement:
--   When the path starts at or below the threshold, finite first strict passage with positive overshoot at a specified time is equivalent to a positive-time crossing with all strictly earlier values at or below the threshold.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open Set
open scoped NNReal
set_option autoImplicit false

theorem strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
    {Ω : Type} (X : NNReal → Ω → Real) (w : Ω)
    (x : Real) (h0 : X 0 w ≤ x) (t : NNReal) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    (Kyprianou.Ch05.PassageFinite X death x w ∧
      Kyprianou.Ch05.passageFiniteTime X death x w = t ∧ x < X t w) ↔
    (0 < t ∧ x < X t w ∧ ∀ s < t, X s w ≤ x) := by sorry
