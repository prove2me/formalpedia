-- Prove2me | Theorems.hex_26.hex_48.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_top
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_top
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T15:47:30.382887+00:00
-- url     : https://prove2.me/theorems/2648c4a3-3e73-593e-8746-d8b49a7a81a7
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: monotone Tauberian step, divergent case
-- statement:
--   Divergent case of the monotone Tauberian step: if $f \ge 0$ is continuous and nondecreasing on $[0,\infty)$ with Laplace transform $G$ for all large $\beta$ and $\beta^2 G(\beta) - \beta f(0) \to +\infty$ in $\overline{\mathbb{R}}$, then the difference quotient $(f(h) - f(0))/h \to +\infty$ as $h \downarrow 0$. Child of part_exercise8_5_ii_v3_tauberian_v2.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2_top :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => ((β ^ 2 * G β - β * f 0 : ℝ) : EReal)) atTop (𝓝 (⊤ : EReal)) →
  Kyprianou.Ch08.HasExtendedRightSlope f (⊤ : EReal) := by
  sorry

end Kyprianou.Ch08.StageB
