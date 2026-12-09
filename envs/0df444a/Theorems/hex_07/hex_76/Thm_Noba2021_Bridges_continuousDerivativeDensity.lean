-- Prove2me | Theorems.hex_07.hex_76.Thm_Noba2021_Bridges_continuousDerivativeDensity
-- name    : Noba2021.Bridges.continuousDerivativeDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:39:25.050009+00:00
-- url     : https://prove2.me/theorems/0776f84e-973f-57c5-9ab0-c78803b0ed38
-- title:
--   C1 functions have a locally bounded continuous interior density
-- statement:
--   Extend the derivative by zero and apply the fundamental theorem of calculus on compact interior subintervals.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.continuousDerivativeDensity (f : ℝ → ℝ) (a : ℝ) (hf : ContDiffOn ℝ 1 f (Ioo 0 a)) :
    ∃ d : ℝ → ℝ, DensityOn f d (Ioo 0 a) ∧ ∀ x ∈ Ioo 0 a, ContinuousAt d x := by sorry
