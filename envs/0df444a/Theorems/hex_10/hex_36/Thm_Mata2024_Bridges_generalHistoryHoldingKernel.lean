-- Prove2me | Theorems.hex_10.hex_36.Thm_Mata2024_Bridges_generalHistoryHoldingKernel
-- name    : Mata2024.Bridges.generalHistoryHoldingKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:13:53.647548+00:00
-- url     : https://prove2.me/theorems/1036a062-e046-572a-a3af-19921acd8c55
-- title:
--   Conditional switching law with arbitrary history and hold weights
-- statement:
--   Conditional switching law with arbitrary history and hold weights. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.generalHistoryHoldingKernel {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j l : E) (hjl : j ≠ l) (n : ℕ)
    (w : ((Fin (n+1)→E)×(Fin n→ℝ≥0)) → ℝ≥0∞) (hw : Measurable w)
    (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
    let P := S.Pmap i
    let B : Set Ω := {ω | S.state n ω = j}
    let C : Set Ω := {ω | S.state (n+1) ω = l}
    let c := ENNReal.ofReal (S.rate j l / exitRate S j)
    (∫⁻ ω in B ∩ C, w (chainHistory S n ω) * ψ (S.hold n ω : ℝ) ∂P) =
      c * (∫⁻ ω in B, w (chainHistory S n ω) ∂P) *
        ∫⁻ t, ψ t ∂expMeasure (exitRate S j) := by sorry
