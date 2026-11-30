-- Prove2me | Theorems.hex_35.hex_7a.Thm_Kyprianou_Ch05_killedClockSurvivesIffFiniteV1
-- name    : Kyprianou.Ch05.killedClockSurvivesIffFiniteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:41:53.862024+00:00
-- url     : https://prove2.me/theorems/357a245e-3436-47b3-b5ae-c3e56af8b4a4
-- title:
--   killedClockSurvivesIffFiniteV1
-- statement:
--   A killed strict passage is finite exactly when the un-killed clock precedes death, with equality of its finite-time representative.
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

theorem Kyprianou.Ch05.killedClockSurvivesIffFiniteV1
    {Omega : Type} (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (x : ℝ) (w : Omega) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < Y t w})) :
    (PassageFinite Y death x w ↔ T < (death w : ENNReal)) ∧
      (T < (death w : ENNReal) → passageFiniteTime Y death x w = T.toNNReal) := by sorry
