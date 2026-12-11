-- Prove2me | Theorems.hex_25.hex_c7.Thm_Mata2024_Bridges_discountedRegulatorOccupationFinite
-- name    : Mata2024.Bridges.discountedRegulatorOccupationFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.206529+00:00
-- url     : https://prove2.me/theorems/25c75391-0e6c-564f-b0a8-161417f14d2b
-- title:
--   Discounted Regulator Occupation Finite
-- statement:
--   Discounted Regulator Occupation Finite. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.discountedRegulatorOccupationFinite {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0 < q) (A : ℝ≥0→Ω→ℝ) (G : Ω×ℝ≥0→ℝ) (hmG : Measurable G)
    (h : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧ ∀ t, A t ω = G (ω,t))
    (hf : (∫⁻ ω,discountedIntegral q (fun t => A t ω) ∂P) < ⊤) :
    Integrable (fun z : Ω×ℝ => Real.exp (-q*z.2)*G (z.1,z.2.toNNReal))
      (P.prod (volume.restrict (Ici (0:ℝ)))) := by sorry
