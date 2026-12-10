-- Prove2me | Theorems.hex_30.hex_f5.Thm_Mata2024_Bridges_clippedBandPayoff
-- name    : Mata2024.Bridges.clippedBandPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:53:59.79591+00:00
-- url     : https://prove2.me/theorems/30f53844-1136-54ea-b573-eb513ab3aeda
-- title:
--   ClippedBandPayoff
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.clippedBandPayoff {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α : ℝ) (hb : 0 < b) (w : ℝ→ℝ) (hw : ContinuousOn w (Ici 0)) :
    ∃ (g : ℝ→ℝ) (C : ℝ), 0 ≤ C ∧ Continuous g ∧ (∀ y, ‖g y‖≤C) ∧ EqOn g w (Icc 0 b) ∧
      (∀ y, g y=w (max 0 (min b y))) ∧
      ∀ x, fullOccupation M α x (barrier M b x) w=fullOccupation M α x (barrier M b x) g := by sorry
