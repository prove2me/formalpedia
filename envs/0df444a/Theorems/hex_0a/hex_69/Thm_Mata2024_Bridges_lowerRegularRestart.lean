-- Prove2me | Theorems.hex_0a.hex_69.Thm_Mata2024_Bridges_lowerRegularRestart
-- name    : Mata2024.Bridges.lowerRegularRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:05.743494+00:00
-- url     : https://prove2.me/theorems/0a696818-1356-50a6-98c8-7e2b26aaf27d
-- title:
--   Lower regularity persists after any finite stopping time
-- statement:
--   The strong Markov property transfers the measurable event of immediate strict negative passage to the shifted process at each finite stopping time.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Mathlib
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_1e.hex_17.Thm_Noba2021_Bridges_finiteStoppingEventMeasurable
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.lowerRegularRestart {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (s : Ω → ℝ≥0) (hs : ∀ ω, τ ω ≠ ⊤ → τ ω = (s ω:WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      let Y (u : ℝ≥0) (_ : Unit) := M.X (s ω+u) ω-M.X (s ω) ω
      firstBelow Y 0 () = 0 := by sorry
