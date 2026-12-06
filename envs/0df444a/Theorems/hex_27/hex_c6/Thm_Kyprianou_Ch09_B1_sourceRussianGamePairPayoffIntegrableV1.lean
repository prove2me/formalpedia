-- Prove2me | Theorems.hex_27.hex_c6.Thm_Kyprianou_Ch09_B1_sourceRussianGamePairPayoffIntegrableV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGamePairPayoffIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:24:41.24113+00:00
-- url     : https://prove2.me/theorems/27c6e3a5-135f-57df-9e16-d32e051e6cf6
-- title:
--   Integrable limits of Russian-game pair payoffs
-- statement:
--   Dominate the pair payoffs and identify their limiting integrals.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology
open Kyprianou.Ch09.B1

/-- The actual payoff for possibly infinite stopping times is integrable
under the common discounted envelope. Ties created only by a deterministic
cutoff approach a zero terminal payoff. -/

theorem Kyprianou.Ch09.B1.sourceRussianGamePairPayoffIntegrableV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (q x δ : ℝ) (τ σ : Ω → WithTop ℝ≥0)
    (D : Ω → ℝ) (hD : Integrable D P) :
    let L := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ) + max x (pathSupAt X t w))
    let H := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ)) *
      (Real.exp (max x (pathSupAt X t w)) + δ * Real.exp (X t w))
    let clip := fun (ρ : Ω → WithTop ℝ≥0) (n : ℕ) w => min (ρ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)
    let R := fun n => russianGameGain X q x δ (clip τ n) (clip σ n)
    (∀ᵐ w ∂P, (∀ t, 0 ≤ L t w ∧ L t w ≤ H t w ∧ H t w ≤ D w) ∧
      Tendsto (fun t => L t w) atTop (𝓝 0)) →
    (∀ n, AEStronglyMeasurable (R n) P) →
    Integrable (russianGameGain X q x δ τ σ) P := by sorry
