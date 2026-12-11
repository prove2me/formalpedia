-- Prove2me | Theorems.hex_36.hex_5e.Thm_Mata2024_Bridges_rawAdaptedConditionalSection
-- name    : Mata2024.Bridges.rawAdaptedConditionalSection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.041844+00:00
-- url     : https://prove2.me/theorems/365ef65b-4486-589d-842a-8fd4aa857e1d
-- title:
--   Raw Adapted Conditional Section
-- statement:
--   Raw Adapted Conditional Section. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.rawAdaptedConditionalSection {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (A : ℝ≥0→Ω→ℝ) (hA : Adapted (S.Fmap i) A)
    (hC : ∀ᵐ ω ∂S.Pmap i, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (V : ℝ≥0×U → ℝ×E) (hV : Measurable V) (Ξ₀ Ξ₁ : Ω→U)
    (hVis : ∀ᵐ ω ∂S.Pmap j, ∀ t, V (t,Ξ₀ ω) = (S.X t ω,S.H t ω))
    (hShift : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V (t,Ξ₁ ω) = (S.X (S.hold 0 ω+t) ω-
        (S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω),S.H (S.hold 0 ω+t) ω))
    (off : (ℝ≥0×(ℝ≥0→ℝ)×ℝ) → ℝ) (hmOff : Measurable off) :
    let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
    let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    ∃ B : ℝ≥0×(C×U)→ℝ, Measurable B ∧
      (∀ h : C, Adapted (S.Fmap j) (fun t ω => B (t,h,Ξ₀ ω))) ∧
      ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        B (t,H ω,Ξ₁ ω) = A (S.hold 0 ω+t) ω-off (H ω) := by sorry
