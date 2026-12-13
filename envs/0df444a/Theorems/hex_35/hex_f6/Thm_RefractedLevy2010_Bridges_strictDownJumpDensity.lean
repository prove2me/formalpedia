-- Prove2me | Theorems.hex_35.hex_f6.Thm_RefractedLevy2010_Bridges_strictDownJumpDensity
-- name    : RefractedLevy2010.Bridges.strictDownJumpDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:53:14.853496+00:00
-- url     : https://prove2.me/theorems/35f6e7da-58f2-540a-9c51-9b2fdc866994
-- title:
--   The strict downward jump payoff is the killed occupation density mark integral
-- statement:
--   Apply full predictable jump compensation, identify the single physical ruin jump, and exchange pre-state with current state at almost every clock time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

theorem RefractedLevy2010.Bridges.strictDownJumpDensity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : Regular U)
    (a : ℝ) (ha : 0 < a) (h0 : ∀ ω, 0 ≤ U 0 ω)
    (hJ : ∀ᵐ ω ∂P, ∀ t > 0, U t ω-leftValue U t ω =
      X.X t ω-Function.leftLim (fun s => X.X s ω) t)
    (q : ℝ) (d : ℝ → ℝ)
    (hD : HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) d)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (hfg : ∀ y, 0 ≤ f y ∧ 0 ≤ g y) :
    (∫⁻ ω, if lower U 0 ω < upper U a ω ∧ U (lower U 0 ω).toNNReal ω < 0 then
      ENNReal.ofReal (Real.exp (-q*(lower U 0 ω).toReal)*f (U (lower U 0 ω).toNNReal ω)*
        g (leftValue U (lower U 0 ω).toNNReal ω)) else 0 ∂P) =
      ∫⁻ y, ENNReal.ofReal (d y) *
        (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂X.ν)  := by sorry
