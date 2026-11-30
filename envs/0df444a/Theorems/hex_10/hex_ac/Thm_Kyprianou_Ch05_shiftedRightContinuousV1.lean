-- Prove2me | Theorems.hex_10.hex_ac.Thm_Kyprianou_Ch05_shiftedRightContinuousV1
-- name    : Kyprianou.Ch05.shiftedRightContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:52:45.785914+00:00
-- url     : https://prove2.me/theorems/10ac0add-96ab-440d-ab0e-dd55911a9d2a
-- title:
--   shiftedRightContinuousV1
-- statement:
--   Subtracting the stopped value from the path shifted by a finite nonnegative time preserves right continuity.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.shiftedRightContinuousV1
    (f : NNReal → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (r : NNReal) :
    ∀ u, ContinuousWithinAt (fun v => f (r+v)-f r) (Ici u) u := by sorry
