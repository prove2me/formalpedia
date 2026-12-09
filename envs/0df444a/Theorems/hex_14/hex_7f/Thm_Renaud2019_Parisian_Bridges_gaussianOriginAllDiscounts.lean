-- Prove2me | Theorems.hex_14.hex_7f.Thm_Renaud2019_Parisian_Bridges_gaussianOriginAllDiscounts
-- name    : Renaud2019.Parisian.Bridges.gaussianOriginAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:32:14.866825+00:00
-- url     : https://prove2.me/theorems/147f1280-2f19-58c4-bf98-f73e0484113a
-- title:
--   Gaussian scale origin and right derivative for every nonnegative discount
-- statement:
--   The Gaussian scale vanishes at zero and the Laplace transform of its derivative is known. The quadratic exponent asymptotic identifies the normalized transform limit with two divided by the Gaussian variance, hence the derivative origin limit.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_7b.hex_9f.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_zero_discount
import Theorems.hex_a0.hex_1f.Thm_AvramDividend_Classical_chat07_scale_weighted_deriv_integrable_positive_halfline
import Theorems.hex_e4.hex_9f.Thm_Renaud2019_Parisian_Bridges_shiftedWeightedDifferentiable
import Theorems.hex_42.hex_85.Thm_Renaud2019_Parisian_Bridges_normalizedLaplaceDeterminesRightLimit

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.gaussianOriginAllDiscounts {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (hσ : 0 < L.σ)
    (hD : ∀ x > 0, DifferentiableAt ℝ W x)
    (hR : Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (derivZeroPlus W)))
    (hLarge : ∃ t : ℝ, 0 < t ∧ ∀ s ≥ t, q < L.ψ s) :
    W 0 = 0 ∧ derivZeroPlus W = ((2/L.σ^2 : ℝ) : EReal) := by sorry
