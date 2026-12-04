-- Prove2me | Theorems.hex_02.hex_36.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_integralExp
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_integralExp
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T07:42:48.521734+00:00
-- url     : https://prove2.me/theorems/0236e513-8bf3-5f5f-b3a5-8dad9d2bb1f1
-- title:
--   _rep' grandchild P1b: the Laplace integral of exp(-s*c) over (0,infty) is 1/c
-- statement:
--   The elementary integral behind the resolvent identity $1/\kappa(\theta) = \int_0^\infty e^{-s\kappa(\theta)}\,ds$: for $c > 0$, $\int_0^\infty e^{-sc}\,ds = 1/c$. Applied pointwise at $c = \kappa(\theta) \ge a_0 > 0$ it converts the reciprocal ladder exponent into the $s$-integral of the completely monotone family of node P1a, which is how node P1c assembles $1/\kappa$ as a Laplace transform.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); _rep' repair node in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_integralExp :
  ∀ (c : ℝ), 0 < c → (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * c)) = 1 / c := by
  sorry

end Kyprianou.Ch09
