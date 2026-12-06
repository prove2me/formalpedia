-- Prove2me | Theorems.hex_45.hex_02.Thm_Kyprianou_Ch09_B1_sourceRussianHighGameOriginalPV1
-- name    : Kyprianou.Ch09.B1.sourceRussianHighGameOriginalPV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:03:12.291873+00:00
-- url     : https://prove2.me/theorems/45021b18-09d7-5610-861b-4f76ea6b96b8
-- title:
--   Original-measure Russian game at a high penalty
-- statement:
--   Use the actual stopped-state continuation kernel and first drawdown contact to compare the high-penalty game against the ordinary Russian option.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09 Kyprianou.Ch09.B1

theorem Kyprianou.Ch09.B1.sourceRussianHighGameOriginalPV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (q x z δ : ℝ) (W : ℝ → ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : ψ 1 < q) (hq0 : 0 < q) (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hW : IsScale ψ q W)
    (hPrem : ∀ y ≥ 0, Real.exp y * scaleZ q W (z-y) ≤ Real.exp y + δ)
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (hFresh : ∀ a ≥ 0,
      (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => X s w))) =
        ENNReal.ofReal (Real.exp a * scaleZ q W (z-a)))
    (hτ : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z)) :
    russianGameValue P F X q x δ = Real.exp x * scaleZ q W (z-x) ∧
      RussianGameSaddle P F X q x δ (firstStrictReflectedAbove X x z) (fun _ => ⊤) := by sorry
