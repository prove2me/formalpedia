-- Prove2me | Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
-- name    : Noba2021.Bridges.exitPayoffIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:55:25.860649+00:00
-- url     : https://prove2.me/theorems/2313024b-9799-5336-a956-00ce18f8fb13
-- title:
--   Competing exit payoffs are integrable
-- statement:
--   Use the adapted càdlàg version and the bounded discount.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_a8.hex_e1.Thm_Noba2021_Bridges_competingExitPayoffMeasurable
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exitPayoffIntegrable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => if firstAbove (fun t w => x+M.X t w) a ω <
        firstBelow (fun t w => x+M.X t w) 0 ω then
        disc q (firstAbove (fun t w => x+M.X t w) a ω) else 0) P ∧
    Integrable (fun ω => if firstBelow (fun t w => x+M.X t w) 0 ω <
        firstAbove (fun t w => x+M.X t w) a ω then
        disc q (firstBelow (fun t w => x+M.X t w) 0 ω) else 0) P := by sorry
