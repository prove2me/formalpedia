-- Prove2me | Theorems.hex_0c.hex_34.Thm_Kyprianou_Ch08_StageB_source_gou_H_martingale_from_conditional_mgf
-- name    : Kyprianou.Ch08.StageB.source_gou_H_martingale_from_conditional_mgf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:05:57.072344+00:00
-- url     : https://prove2.me/theorems/0c3458a0-bace-5d1f-9504-2fd6fc9c8393
-- title:
--   OU transform martingale from the source conditional moments
-- statement:
--   For a generalized OU input with log-jump integrability and finite H at its start, the conditional positive exponential moment formula implies the discounted H martingale on its given filtration.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Basic

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_H_martingale_from_conditional_mgf {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : GOUInput Ω P) (ψ : ℝ → ℝ) (y ν : ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P M.driver) ψ)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure)
    (hIy : HIsIntegrable ψ M.meanReversion ν y)
    (h0 : ∀ᵐ w ∂P, GOUPath M y 0 w = y)
    (hMGFI : ∀ (t : ℝ≥0) (v : ℝ), 0 < v →
      Integrable (fun w => Real.exp (v*GOUPath M y t w)) P)
    (hCond : ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (B : Set Ω), @MeasurableSet Ω (M.filtration s) B →
      ∀ v : ℝ, 0 < v →
        let r := M.meanReversion
        let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
        let A := fun z : ℝ => (1/r) * (∫ u in (0 : ℝ)..z, ψ u/u)
        (∫ w in B, Real.exp (v*GOUPath M y t w) ∂P) =
          Real.exp (A v-A (c*v)) *
            ∫ w in B, Real.exp ((c*v)*GOUPath M y s w) ∂P) :
    Martingale (fun (t : ℝ≥0) w =>
      Real.exp (-(M.meanReversion*ν)*(t:ℝ))*Htransform ψ M.meanReversion ν (GOUPath M y t w))
      M.filtration P := by sorry
