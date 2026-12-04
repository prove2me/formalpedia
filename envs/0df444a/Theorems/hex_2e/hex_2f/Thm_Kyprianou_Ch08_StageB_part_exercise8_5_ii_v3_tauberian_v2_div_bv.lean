-- Prove2me | Theorems.hex_2e.hex_2f.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_div_bv
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div_bv
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T19:19:36.107398+00:00
-- url     : https://prove2.me/theorems/2e2f78d2-cf55-525b-b0a2-b0fa9dc68e22
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: doubling divergence input, bounded variation with infinite jump mass
-- statement:
--   Site input for the doubling Tauberian step at the bounded-variation, infinite-jump-mass site of Exercise 8.5(ii) v3: with $\Phi(\beta) = \beta^2 (\psi(\beta) - q)^{-1} - \beta W^{(q)}(0)$ and $W^{(q)}(0) = 1/d$, $\Phi(2\beta) - 4e^{-4}\Phi(\beta) \to +\infty$. Here $\Phi(\beta) = (q + J(\beta))/(d(\psi(\beta)/\beta - q/\beta))$ with $J$ the uncompensated jump integral, $J(2\beta) \ge J(\beta)$ pointwise, $J(\beta) \to \infty$, and the denominator factor tends to $d^2$, giving $\Phi(2\beta) \ge \frac45 \Phi(\beta)$ eventually. Feeds part_exercise8_5_ii_v3 via part_exercise8_5_ii_v3_tauberian_v2_div.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood) for scale functions, repair R1 bypassing the falsified divergent case.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2_div_bv :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ q : ℝ, 0 ≤ q →
      HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure →
      D.triplet.levyMeasure (Set.Iio (0 : ℝ)) = ⊤ →
      Tendsto (fun β : ℝ => ((2 * β) ^ 2 * (ψ (2 * β) - q)⁻¹ - (2 * β) * W q 0)
        - 4 * Real.exp (-4) * (β ^ 2 * (ψ β - q)⁻¹ - β * W q 0)) atTop atTop := by
  sorry

end Kyprianou.Ch08.StageB
