-- Prove2me | Theorems.hex_46.hex_06.Thm_Kyprianou_Ch09_Games_russianGamePenaltyThresholdUniqueV1
-- name    : Kyprianou.Ch09.Games.russianGamePenaltyThresholdUniqueV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:48:19.996477+00:00
-- url     : https://prove2.me/theorems/4606cab8-6c3a-53b3-8963-4a0f1760ccab
-- title:
--   Unique low-penalty threshold for the Russian stopping game
-- statement:
--   A positive continuous scale function makes its positive-discount scale primitive strictly increasing, so the penalty equation has one solution below the given threshold.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set
open Kyprianou.Ch09.B1

/-- The lower exercise-9.2 threshold is the unique point between zero and
the Russian threshold where the scale primitive reaches the penalty. -/

theorem Kyprianou.Ch09.Games.russianGamePenaltyThresholdUniqueV1 (ψ W : ℝ → ℝ) (q a δ : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hδ : 0 < δ) (hW : IsScale ψ q W)
    (hWpos : ∀ x ∈ Icc 0 a, 0 < W x)
    (hδhi : 1 + δ < scaleZ q W a) :
    ∃! z : ℝ, 0 < z ∧ z < a ∧ scaleZ q W z = 1 + δ := by sorry
