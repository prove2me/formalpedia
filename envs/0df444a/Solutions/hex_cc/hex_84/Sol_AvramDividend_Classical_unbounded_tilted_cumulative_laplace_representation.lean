-- Prove2me | solution 1 for AvramDividend.Classical.unbounded_tilted_cumulative_laplace_representation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-07T15:17:49.892002+00:00
-- url     : https://prove2.me/submissions/9b768ecf-657d-4a57-9c37-a2efa6ce7256

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_cb.hex_0b.Thm_AvramDividend_Classical_unbounded_variation_gaussian_or_infinite_small_jump_moment
import Theorems.hex_d2.hex_e3.Thm_AvramDividend_Classical_unbounded_tilted_cumulative_laplace_representation_of_gaussian
import Theorems.hex_ee.hex_c8.Thm_AvramDividend_Classical_unbounded_tilted_cumulative_laplace_representation_of_infinite_small_jump

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation) :
    ∃ (β : Measure ℝ) (φ b : ℝ),
      0 < φ ∧
      (∀ x : ℝ, β (Iic x) ≠ ⊤) ∧
      (∀ x : ℝ, 0 < x → 0 < β (Iic x)) ∧
      ∀ θ : ℝ, b < θ →
        IntegrableOn (fun x : ℝ => Real.exp (-θ * x) *
          (Real.exp (-φ * x) * W x)) (Ioi 0) ∧
        IntegrableOn (fun x : ℝ => Real.exp (-θ * x) *
          (β (Iic x)).toReal) (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) *
          (Real.exp (-φ * x) * W x) =
          ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) *
            (β (Iic x)).toReal := by
  rcases unbounded_variation_gaussian_or_infinite_small_jump_moment X hnbv with
    hσ | hvar
  · exact unbounded_tilted_cumulative_laplace_representation_of_gaussian
      X hX q hq W hW hσ
  · exact unbounded_tilted_cumulative_laplace_representation_of_infinite_small_jump
      X hX q hq W hW hvar
