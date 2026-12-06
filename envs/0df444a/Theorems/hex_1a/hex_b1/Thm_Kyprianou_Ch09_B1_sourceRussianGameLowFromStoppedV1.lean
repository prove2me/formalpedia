-- Prove2me | Theorems.hex_1a.hex_b1.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowFromStoppedV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameLowFromStoppedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:53:49.117412+00:00
-- url     : https://prove2.me/theorems/1ab192fc-aae7-5f36-a828-d424aff9259c
-- title:
--   Low-penalty saddle from stopped comparisons
-- statement:
--   Pass the two stopped-payoff inequalities through the cutoff and settlement limits.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology
open Kyprianou.Ch09.B1

/-- The exact low-penalty saddle follows from bounded-clock candidate bounds,
geometric contacts, and a common terminal envelope. Sup/inf allows
opponent times equal to infinity. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameLowFromStoppedV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x z δ : ℝ) (v : ℝ → ℝ)
    (τs σs : Ω → WithTop ℝ≥0) (hτs : AdmissibleStop F τs) (hσs : AdmissibleStop F σs)
    (hx : 0 ≤ x) (hOb : ∀ y ≥ 0, Real.exp y ≤ v y ∧ v y ≤ Real.exp y+δ)
    (hL : ∀ y ≥ z, v y = Real.exp y) (hU : v 0 = 1+δ) :
    let M := fun (t : ℝ≥0) w => max x (pathSupAt X (↑t : WithTop ℝ≥0) w)
    let Y := fun t w => M t w - X t w
    let A := fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ) + X t w)
    let G := fun t w => A t w * v (Y t w)
    let L := fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ) + M t w)
    let H := fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ)) *
      (Real.exp (M t w) + δ * Real.exp (X t w))
    (∀ᵐ w ∂P, ∀ t, 0 ≤ Y t w) →
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, τs w = ↑t → z ≤ Y t w) →
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, σs w = ↑t → Y t w = 0) →
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σs w → M t w = x) →
    (∃ D : Ω → ℝ, Integrable D P ∧ ∀ᵐ w ∂P,
      (∀ t, 0 ≤ L t w ∧ L t w ≤ H t w ∧ H t w ≤ D w) ∧
      Tendsto (fun t => L t w) atTop (𝓝 0) ∧ Tendsto (fun t => H t w) atTop (𝓝 0)) →
    (∀ τ σ : Ω → WithTop ℝ≥0, AdmissibleStop F τ → AdmissibleStop F σ →
      (∀ᵐ w ∂P, min (τ w) (σ w) ≠ ⊤) → Integrable (russianGameGain X q x δ τ σ) P) →
    (∀ (τ : Ω → WithTop ℝ≥0) (n : ℕ), AdmissibleStop F τ →
      (∀ w, τ w ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0)) →
      let T := fun w => (τ w).untopD (0 : ℝ≥0)
      Integrable (fun w => G (T w) w) P ∧
      ((∀ᵐ w ∂P, τ w ≤ τs w) → v x ≤ ∫ w, G (T w) w ∂P) ∧
      ((∀ᵐ w ∂P, M (T w) w = x) → (∫ w, G (T w) w ∂P) ≤ v x)) →
    russianGameValue P F X q x δ = v x ∧ RussianGameSaddle P F X q x δ τs σs := by sorry
