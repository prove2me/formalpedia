-- Prove2me | Theorems.hex_27.hex_4d.Thm_Mata2024_Bridges_switchShiftedDiscount
-- name    : Mata2024.Bridges.switchShiftedDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:54:53.394214+00:00
-- url     : https://prove2.me/theorems/274d9831-1199-5b12-8e20-2818779a614e
-- title:
--   Switch Shifted Discount
-- statement:
--   Switch Shifted Discount. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchShiftedDiscount {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i,
      let T := S.hold 0 ω
      (∀ s : ℝ≥0, s ≤ T → discount S s ω = Real.exp (-(S.q i)*(s:ℝ))) ∧
        ∀ s : ℝ≥0, discount S (T+s) ω =
          Real.exp (-(S.q i)*(T:ℝ)) *
            Real.exp (-(∫ v in (0:ℝ)..(s:ℝ),S.q (S.H (T+v.toNNReal) ω))) := by sorry
