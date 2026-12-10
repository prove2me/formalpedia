-- Prove2me | Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
-- name    : Mata2024.Bridges.switchDiscountBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:09:29.379851+00:00
-- url     : https://prove2.me/theorems/3633033a-fce6-5c6a-aa2a-01dccfee968f
-- title:
--   Fixed exponential bounds for the regime-dependent discount
-- statement:
--   Finite positive regime rates bracket the stochastic discount between two deterministic exponentials.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchDiscountBound {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) :
    ∃ a b : ℝ, 0 < a ∧ (∀ i, a ≤ S.q i ∧ S.q i ≤ b) ∧
      ∀ i, ∀ᵐ ω ∂S.Pmap i,
        Measurable (fun t : ℝ => S.q (S.H t.toNNReal ω)) ∧
        ∀ t : ℝ≥0,
          Real.exp (-b*(t:ℝ)) ≤ discount S t ω ∧ discount S t ω ≤ Real.exp (-a*(t:ℝ)) := by sorry
