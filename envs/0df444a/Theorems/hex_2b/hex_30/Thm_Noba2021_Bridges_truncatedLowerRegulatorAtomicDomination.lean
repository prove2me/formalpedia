-- Prove2me | Theorems.hex_2b.hex_30.Thm_Noba2021_Bridges_truncatedLowerRegulatorAtomicDomination
-- name    : Noba2021.Bridges.truncatedLowerRegulatorAtomicDomination
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:07.25961+00:00
-- url     : https://prove2.me/theorems/2b305635-21ae-57ec-b67b-50585f067f03
-- title:
--   A singular lower regulator inherits the driver’s atomic domination on compact times
-- statement:
--   Clip increments to the finite horizon, extend dominance to measures, and remove the mutually singular upper regulator.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.truncatedLowerRegulatorAtomicDomination (R L D : Measure ℝ) (T : ℝ) (hT : 0 ≤ T)
    [IsFiniteMeasure (R.restrict (Ioc 0 T))] [IsFiniteMeasure (L.restrict (Ioc 0 T))]
    [IsFiniteMeasure D]
    (hSing : R ⟂ₘ L)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → R (Ioc s t) ≤ D (Ioc s t)+L (Ioc s t)) :
    R.restrict (Ioc 0 T) ≤ D := by sorry
