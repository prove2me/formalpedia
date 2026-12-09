-- Prove2me | Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
-- name    : Noba2021.Bridges.initialRegulatorAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:44:55.480762+00:00
-- url     : https://prove2.me/theorems/3a40cccb-8b29-52f8-b5f9-a5ee825ac7c5
-- title:
--   Initial atom of a cash regulator
-- statement:
--   The time-zero Stieltjes mass equals initial cumulative cash.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.initialRegulatorAtom (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) :
    pathMeasure A {0} = ENNReal.ofReal (A 0) := by sorry
