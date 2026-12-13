-- Prove2me | Theorems.hex_35.hex_8e.Thm_RefractedLevy2010_Bridges_negativeCutoffSplitPath
-- name    : RefractedLevy2010.Bridges.negativeCutoffSplitPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:49.481997+00:00
-- url     : https://prove2.me/theorems/358ebfe9-97f9-56f8-8385-43e712268e8a
-- title:
--   Exactly split negative cutoff marks into a common large-jump component and small marks
-- statement:
--   Exactly split negative cutoff marks into a common large-jump component and small marks.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativeCutoffSplitPath {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P) :
    let Raw (B : Set ℝ) (t : ℝ≥0) (ω : Ω) :=
      -(∫⁻ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B,ENNReal.ofReal (-z.2) ∂poissonRandomMeasure K J ω).toReal
    let B₀ := Iic (-1:ℝ)
    let B₁ (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {z : ℝ | ((n:ℝ)+1)⁻¹ ≤ |z|}
    ∀ᵐ ω ∂P,∀ (n : ℕ) (t : ℝ≥0), Raw (Iic (-((n:ℝ)+1)⁻¹)) t ω = Raw B₀ t ω+Raw (B₁ n) t ω  := by sorry
