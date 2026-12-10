-- Prove2me | Theorems.hex_13.hex_d4.Thm_Mata2024_Bridges_drawdownPotentialContinuousGivenAtomless
-- name    : Mata2024.Bridges.drawdownPotentialContinuousGivenAtomless
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:13:42.350552+00:00
-- url     : https://prove2.me/theorems/13d4b10f-b5fd-5c1c-a241-c3916f65b250
-- title:
--   Drawdown Potential Continuous Given Atomless
-- statement:
--   Drawdown Potential Continuous Given Atomless. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownPotentialContinuousGivenAtomless {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (θ C : ℝ) (hθ : 0 < θ) (f : ℝ → ℝ) (hf : Measurable f)
    (hF : ∀ x, 0 ≤ f x ∧ f x ≤ C) (a : ℝ) (ha : 0 ≤ a)
    (D : ℝ≥0→Ω→ℝ)
    (hDJ : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1))
    (hTm : ∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞)))
    (hData : ∀ᵐ ω ∂P, ∀ b ≥ 0, (∀ t,upper M b b t ω = b-D t ω) ∧
        strictBelow (upper M b b) 0 ω = Noba2021.firstAbove D b ω)
    (hCont : ∀ᵐ ω ∂P, ContinuousAt (fun b => (Noba2021.firstAbove D b ω : ℝ≥0∞)) a)
    (hSample : ∀ᵐ p ∂(P.prod (volume.restrict (Ici (0:ℝ)))),
      (p.2.toNNReal : WithTop ℝ≥0) < Noba2021.firstAbove D a p.1 →
        ContinuousAt f (a-D p.2.toNNReal p.1)) :
    ContinuousWithinAt (fun b => Hres M θ b f b) (Ici (0:ℝ)) a := by sorry
