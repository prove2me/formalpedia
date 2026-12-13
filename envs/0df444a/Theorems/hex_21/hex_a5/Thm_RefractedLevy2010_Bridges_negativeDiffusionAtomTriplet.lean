-- Prove2me | Theorems.hex_21.hex_a5.Thm_RefractedLevy2010_Bridges_negativeDiffusionAtomTriplet
-- name    : RefractedLevy2010.Bridges.negativeDiffusionAtomTriplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:53.300103+00:00
-- url     : https://prove2.me/theorems/21a5a9e1-3fc2-5d2c-8e44-6610a68901f5
-- title:
--   Exact negative compound-Poisson jump atom and bounded-variation drift
-- statement:
--   Exact negative compound-Poisson jump atom and bounded-variation drift.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativeDiffusionAtomTriplet (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ρ (Ici 0)=0)
    (c σ v : ℝ) (hσ : 0≤σ) (hv : 0<v) (hlarge : σ<v) :
    let η := ρ + if σ=0 then 0 else ENNReal.ofReal (v^2) • Measure.dirac (-(σ/v))
    IsFiniteMeasure η ∧ η (Ici 0)=0 ∧
    (∫⁻ z,ENNReal.ofReal (min 1 (z^2)) ∂η)<⊤ ∧
    (∫⁻ z in Ioo (-1:ℝ) 0,ENNReal.ofReal |z| ∂η)<⊤ ∧
    ((c - ∫ z in Ioo (-1:ℝ) 0,z ∂η)=(c - ∫ z in Ioo (-1:ℝ) 0,z ∂ρ)+σ*v) ∧
    ∀ θ,0≤θ →
      laplaceExponent c 0 η θ=laplaceExponent c 0 ρ θ+v^2*(Real.exp (-(σ/v)*θ)-1+(σ/v)*θ)  := by sorry
