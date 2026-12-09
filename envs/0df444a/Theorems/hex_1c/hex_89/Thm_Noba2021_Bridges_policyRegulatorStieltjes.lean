-- Prove2me | Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
-- name    : Noba2021.Bridges.policyRegulatorStieltjes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:19:18.959795+00:00
-- url     : https://prove2.me/theorems/1c897068-9234-5c32-bfe5-91ad34ff7331
-- title:
--   Stieltjes bundle for an admissible regulator
-- statement:
--   The càdlàg nondecreasing cash path extends by zero before time zero to the benchmark Stieltjes measure, including any initial atom.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Set Filter Noba2021
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.policyRegulatorStieltjes (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) :
    ∃ B : StieltjesFunction ℝ, (∀ t < 0, B t = 0) ∧
      (∀ t : ℝ≥0, B (t : ℝ) = A t) ∧ B.measure = pathMeasure A := by sorry
