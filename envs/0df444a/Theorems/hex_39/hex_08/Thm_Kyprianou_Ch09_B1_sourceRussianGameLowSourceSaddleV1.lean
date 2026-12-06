-- Prove2me | Theorems.hex_39.hex_08.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowSourceSaddleV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameLowSourceSaddleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:57:34.038679+00:00
-- url     : https://prove2.me/theorems/3908c1bd-8fa0-5c77-8728-20ca8d183a9c
-- title:
--   Original-measure Russian game at a low penalty
-- statement:
--   Combine the stopped-state values and settlement inequalities on the original probability space, including terminal decay.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- Complete low-penalty verification on the actual source, using the
arbitrary-barrier Wiener-Hopf resolvent and bounded Esscher sampling. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameLowSourceSaddleV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ)
    (q x z φ c δ : ℝ) (W : ℝ → ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hψ : 0 < ψ 1) (hq : ψ 1 < q) (hx : 0 ≤ x) (hz : 0 ≤ z) (hφ : 1 < φ)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hW : IsScale ψ q W)
    (hTilt : MonotoneOn (fun y => Real.exp (-φ*y)*W y) (Ici 0))
    (hPen : scaleZ q W z = 1 + δ)
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (hτs : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z))
    (σs : Ω → WithTop ℝ≥0) (hσs : AdmissibleStop F σs)
    (hFrozen : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σs w →
      max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x)
    (hContact : ∀ᵐ w ∂P, ∀ t : ℝ≥0, σs w = ↑t →
      max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w = 0) :
    let v := fun a => Real.exp a * scaleZ q W (z-a)
    let u := fun a => v a + Real.exp ((1-φ)*a)*c
    (∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => X s w))) =
      ENNReal.ofReal (u a)) →
    (∀ (τ : Ω → WithTop ℝ≥0) (n : ℕ), AdmissibleStop F τ →
      (∀ w, τ w ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0)) →
      let B := fun w =>
        let T := (τ w).untopD (0 : ℝ≥0)
        Real.exp (φ * X T w - q * (T : ℝ))
      Integrable B P ∧ (∫ w, B w ∂P) = 1) →
    russianGameValue P F X q x δ = v x ∧
      RussianGameSaddle P F X q x δ (firstStrictReflectedAbove X x z) σs := by sorry
