-- Prove2me | Theorems.hex_32.hex_04.Thm_Mata2024_Bridges_smoothnessAdapter
-- name    : Mata2024.Bridges.smoothnessAdapter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:51:10.529757+00:00
-- url     : https://prove2.me/theorems/3204aa83-f3c6-5776-b137-8eb28b50bce6
-- title:
--   Adapter between the derivative and density verification classes
-- statement:
--   Extend the first derivative by zero outside the positive half-line. The fundamental theorem of calculus identifies it as the required density on the half-line.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.smoothnessAdapter (f d e : ℝ → ℝ) (hf : Cline1 f d) :
    let d' := (Ioi (0:ℝ)).piecewise d (fun _ => 0)
    Noba2021.Cline1 f d' ∧ EqOn d' d (Ioi 0) ∧
      (Cline2 f d e → Noba2021.Cline2 f d' e) := by sorry
