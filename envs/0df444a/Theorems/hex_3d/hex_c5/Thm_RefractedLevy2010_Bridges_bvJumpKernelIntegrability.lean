-- Prove2me | Theorems.hex_3d.hex_c5.Thm_RefractedLevy2010_Bridges_bvJumpKernelIntegrability
-- name    : RefractedLevy2010.Bridges.bvJumpKernelIntegrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:07:08.520712+00:00
-- url     : https://prove2.me/theorems/3dc53f4f-6de3-5904-a092-fcc62208a6b3
-- title:
--   Local and exponential integrability of the shifted jump kernel
-- statement:
--   The scale factor on each negative jump is at most its starting-level value. The bounded-variation tail gives local integrability, and the exponential handles the remaining bounded tail.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.bvJumpKernelIntegrability {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (m : ℝ) (hm : 0 ≤ m) :
    let J (s : ℝ) := ∫ y in Iio (-s), W (s+y+m) ∂X.ν
    Measurable J ∧ (∀ s, 0 ≤ J s) ∧
      (∀ R : ℝ, 0 ≤ R → IntegrableOn J (Ioc 0 R)) ∧
      ∀ θ : ℝ, 0 < θ → IntegrableOn (fun s => Real.exp (-(θ*s))*J s) (Ioi 0)  := by sorry
