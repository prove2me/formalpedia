-- Prove2me | Theorems.hex_37.hex_1f.Thm_Noba2021_Bridges_classicalLevyRightContinue
-- name    : Noba2021.Bridges.classicalLevyRightContinue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:28:45.826373+00:00
-- url     : https://prove2.me/theorems/371f841f-bcb2-5fcd-aac3-bb3e20eba6b2
-- title:
--   Right-continuous filtration without changing a classical Lévy process
-- statement:
--   Pass to the standard right-continuous filtration while keeping paths and all triplet entries unchanged.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalLevyRightContinue {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : SpectrallyNegativeLevy P F) :
    ∃ (Y : SpectrallyNegativeLevy P F.rightCont),
      Y.X=X.X ∧ Y.c=X.c ∧ Y.σ=X.σ ∧ Y.ν=X.ν := by sorry
