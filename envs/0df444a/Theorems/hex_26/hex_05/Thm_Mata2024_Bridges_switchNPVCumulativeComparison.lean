-- Prove2me | Theorems.hex_26.hex_05.Thm_Mata2024_Bridges_switchNPVCumulativeComparison
-- name    : Mata2024.Bridges.switchNPVCumulativeComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:16:30.396239+00:00
-- url     : https://prove2.me/theorems/26050a09-040d-5e87-a9c0-8258d80d60f4
-- title:
--   Discounted cash comparison from cumulative path bounds
-- statement:
--   Discounted cash comparison from cumulative path bounds. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchNPVCumulativeComparison {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (hx : 0 ≤ x) (A B : ℝ≥0 → Ω → ℝ)
    (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧
      0 ≤ A 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hB : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => B t ω) ∧
      0 ≤ B 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t)
    (h : ∀ᵐ ω ∂S.Pmap i, ∀ t, A t ω ≤ x+B t ω) :
    switchNPV S i A ≤ ENNReal.ofReal x + switchNPV S i B := by sorry
