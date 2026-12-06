-- Prove2me | Theorems.hex_15.hex_0e.Thm_Kyprianou_Ch09_ClockCountermodel_oldExercise91iFalse
-- name    : Kyprianou.Ch09.ClockCountermodel.oldExercise91iFalse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:42:09.676795+00:00
-- url     : https://prove2.me/theorems/150ecc93-135f-5809-90de-c1d248856481
-- title:
--   Counterexample to the old Exercise 9.1(i) without clock measurability
-- statement:
--   For the exact old Exercise 9.1(i) formulation, the weak-passage identity is false. A unit drift and an unmeasurable time whose strict tails have the correct outer measures make the left-hand side 1−exp(−1) and the right-hand side 1.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_3d.hex_57.Def_Kyprianou_Ch09_ClockCountermodel

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

open Kyprianou.Ch09 Kyprianou.Ch09.ClockCountermodel

theorem Kyprianou.Ch09.ClockCountermodel.oldExercise91iFalse : ¬ Kyprianou.Ch09.exercise9_1_i := by sorry
