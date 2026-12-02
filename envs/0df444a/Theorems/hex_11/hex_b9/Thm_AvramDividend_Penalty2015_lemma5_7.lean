-- Prove2me | Theorems.hex_11.hex_b9.Thm_AvramDividend_Penalty2015_lemma5_7
-- name    : AvramDividend.Penalty2015.lemma5_7
-- status  : Open
-- author  : @WillR
-- created : 2026-12-01T19:12:36.729213+00:00
-- url     : https://prove2.me/theorems/11b94012-60e3-5cc1-8e9e-7db9942a66f5
-- title:
--   Lemma 5.7 (Asymptotic ratio and one-sided derivatives)
-- statement:
--   The ratio of the canonical transform to the scale function converges to the coefficient in equation (5.9). The transform has left and right derivatives at positive reserves, with the Stieltjes formula and derivative jump in equation (5.14). Its right derivative at zero has the appropriate bounded- or unbounded-variation form. The right derivative is right-continuous at positive reserves and is continuous there for a continuously differentiable payoff, as established in the proof of part (iii).
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 5.7.

import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma5_7 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPayoff L.ν 0 w) :
    let F := gerberFunction L q W w
    let J := gerberSource L q w
    let b := derivWithin w (Iic 0) 0
    let d := fun x : ℝ => derivWithin F (Ici x) x
    Tendsto (fun x => F x / W x) atTop (𝓝 (gerberCoefficient L q w)) ∧
    (∀ x : ℝ, 0 < x →
      ∃ dl jLeft : ℝ,
        HasDerivWithinAt F dl (Iic x) x ∧
        HasDerivWithinAt F (d x) (Ici x) x ∧ Tendsto J (𝓝[<] x) (𝓝 jLeft) ∧
        d x = b - (∫ y in Ico (0 : ℝ) x, J (x - y) ∂stieltjesMeasure W) ∧
        d x = dl - W 0 * (J x - jLeft)) ∧
    (¬ L.BoundedVariation → HasDerivWithinAt F b (Ici 0) 0) ∧
    (L.BoundedVariation → ∃ j : ℝ, Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 j) ∧
      HasDerivWithinAt F (b - W 0 * j) (Ici 0) 0) ∧
    (∀ x : ℝ, 0 < x → ContinuousWithinAt d (Ici x) x) ∧
    (ContDiffOn ℝ 1 w (Iic 0) → ContinuousOn d (Ioi 0)) := by
  sorry

end AvramDividend.Penalty2015
