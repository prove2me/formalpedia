-- Prove2me | Theorems.hex_24.hex_99.Thm_Noba2021_Bridges_upperReflectedLowerLevelShift
-- name    : Noba2021.Bridges.upperReflectedLowerLevelShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:52:11.800218+00:00
-- url     : https://prove2.me/theorems/249904b8-a3af-5a78-87ee-11e00cb89ebf
-- title:
--   Translation moves a reflected lower boundary to zero
-- statement:
--   Subtract the same amount from the cap and initial reserve and translate the strict crossing test.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.upperReflectedLowerLevelShift {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x l : ℝ) :
    firstBelow (upper M a x) l = firstBelow (upper M (a-l) (x-l)) 0 := by sorry
