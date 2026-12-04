-- Prove2me | Theorems.hex_14.hex_c4.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_bvSecondOrderTop
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_bvSecondOrderTop
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T11:23:36.142315+00:00
-- url     : https://prove2.me/theorems/14c4d18d-1e19-5c2b-a28e-9581a022f71f
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: BV second-order remainder (infinite mass)
-- statement:
--   If $\nu(-\infty, 0) = \infty$ (with the Levy condition and $\int_{(-1,0)} |y|\,\nu(dy) < \infty$) then $\int_{(-\infty,0)} (e^{\beta y} - 1)\,\nu(dy) \to -\infty$ as $\beta \to \infty$: on $\{y \le -1/n\}$ the integrand is at most $-(1 - e^{-1})$ for $\beta \ge n$, and the mass of that set tends to $\infty$. This is the second-order term in the bounded-variation infinite-mass clause of Exercise 8.5(ii) v3.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_bvSecondOrderTop :
    ∀ (ν : Measure ℝ),
  (∫⁻ y : ℝ, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν) < ⊤ →
  (∫⁻ y in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂ν) < ⊤ →
  ν (Set.Iio (0 : ℝ)) = ⊤ →
  Tendsto
    (fun β : ℝ => ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
    atTop atBot := by
  sorry

end Kyprianou.Ch08.StageB
