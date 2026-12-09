-- Prove2me | Theorems.hex_0d.hex_15.Thm_Noba2021_Bridges_regulatorCellIntegralConverges
-- name    : Noba2021.Bridges.regulatorCellIntegralConverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:20.815058+00:00
-- url     : https://prove2.me/theorems/0d159665-0df3-508d-b892-68327e86ccca
-- title:
--   Bounded convergence of expected regulator-cell integrals
-- statement:
--   Apply pathwise Stieltjes dominated convergence and then an integrable terminal regulator bound in expectation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.regulatorCellIntegralConverges {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → Measure ℝ) (T C : ℝ) (hC : 0≤C)
    (A : Ω → ℝ) (hA : Integrable A P)
    (hν : ∀ᵐ ω ∂P, ν ω (Ioc 0 T)<⊤ ∧ (ν ω (Ioc 0 T)).toReal≤A ω)
    (f : ℕ → Ω → ℝ → ℝ) (g : Ω → ℝ → ℝ)
    (hm : ∀ᵐ ω ∂P, (∀ n, AEStronglyMeasurable (f n ω) ((ν ω).restrict (Ioc 0 T))) ∧
                       AEStronglyMeasurable (g ω) ((ν ω).restrict (Ioc 0 T)))
    (hb : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T), ‖f n ω s‖≤C)
    (hlim : ∀ᵐ ω ∂P, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T),
      Tendsto (fun n => f n ω s) atTop (𝓝 (g ω s)))
    (hmeas : ∀ n, AEStronglyMeasurable (fun ω => ∫ s in Ioc 0 T,f n ω s ∂ν ω) P) :
    Tendsto (fun n => ∫ ω, ∫ s in Ioc 0 T,f n ω s ∂ν ω ∂P) atTop
      (𝓝 (∫ ω, ∫ s in Ioc 0 T,g ω s ∂ν ω ∂P)) := by sorry
