-- Prove2me | Theorems.hex_1b.hex_05.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T11:21:05.754145+00:00
-- url     : https://prove2.me/theorems/1b051642-b1c3-5623-a84a-39c0286b5aae
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: monotone Tauberian step
-- statement:
--   Monotone Tauberian theorem (Hardy-Littlewood form): if $f \ge 0$ is continuous and nondecreasing on $[0,\infty)$ with Laplace transform $G(\beta) = \int_0^\infty e^{-\beta x} f(x)\,dx$ for all large $\beta$, and $\beta^2 G(\beta) - \beta f(0)$ converges in $\overline{\mathbb{R}}$ to $d$, then the difference quotient $(f(h) - f(0))/h$ converges to $d$ in $\overline{\mathbb{R}}$ as $h \downarrow 0$. This is the Laplace-to-slope Tauberian step needed for Exercise 8.5(ii) v3.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
import Definitions.hex_5c.hex_07.Def_Kyprianou_Ch08_ScaleFramework
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (d : EReal),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => ((β ^ 2 * G β - β * f 0 : ℝ) : EReal)) atTop (𝓝 d) →
  Kyprianou.Ch08.HasExtendedRightSlope f d := by
  sorry

end Kyprianou.Ch08.StageB
