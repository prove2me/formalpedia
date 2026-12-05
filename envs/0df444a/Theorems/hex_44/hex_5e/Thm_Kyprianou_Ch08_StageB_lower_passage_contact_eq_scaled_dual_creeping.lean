-- Prove2me | Theorems.hex_44.hex_5e.Thm_Kyprianou_Ch08_StageB_lower_passage_contact_eq_scaled_dual_creeping
-- name    : Kyprianou.Ch08.StageB.lower_passage_contact_eq_scaled_dual_creeping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:27:45.786382+00:00
-- url     : https://prove2.me/theorems/445e5e4f-0ccc-5b65-8ecd-3fe0f40ceed0
-- title:
--   Strict lower passage contact equals unit-level creeping for the scaled dual
-- statement:
--   Let x<0 and start a real path X at the origin. Reflect and rescale the path by setting Y_t=-X_t/(-x). The probability of a finite first strict lower passage of X at x with terminal value x is exactly the unit-level upward creeping probability of Y, with no killing. This equality compares the two events path by path and requires no Lévy assumptions.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch05

theorem Kyprianou.Ch08.StageB.lower_passage_contact_eq_scaled_dual_creeping {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (hx : x < 0) :
    (P {ω | postPassageValue X (tauMinus X x ω) ω = some x}).toReal =
      creepingProbability P (fun t ω => -(X t ω / (-x)))
        (fun _ => (⊤ : WithTop ℝ≥0)) 1 := by sorry
