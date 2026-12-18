-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_yao_best_response
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:05:03.868751+00:00
-- url     : https://prove2.me/submissions/b5ebae86-db69-442f-ab7c-3d0e9794b2c7

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

/-- The aggregator's best response `f*` to the adversary of Theorem 3.4 attains the Yao average
`31/1326`. -/
theorem binRegret_yao_best_response :
    let fstar : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if x₁ = 1/6 ∧ x₂ = 1/6 then 7/78 else if x₁ = 5/6 ∧ x₂ = 5/6 then 71/78 else 1/2
    (binRegret fstar 0 (5/6) (1/2) 0 (3/4) 0 (3/4) +
      binRegret fstar (1/6) 1 (1/2) (1/4) 1 (1/4) 1) / 2 = 31 / 1326 := by
  intro fstar
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg, fstar]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    let fstar : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if x₁ = 1/6 ∧ x₂ = 1/6 then 7/78 else if x₁ = 5/6 ∧ x₂ = 5/6 then 71/78 else 1/2
    (binRegret fstar 0 (5/6) (1/2) 0 (3/4) 0 (3/4) +
      binRegret fstar (1/6) 1 (1/2) (1/4) 1 (1/4) 1) / 2 = 31 / 1326 :=
  binRegret_yao_best_response
