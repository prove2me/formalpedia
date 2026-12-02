-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.tsum_boundaryCentralCoeff_odd_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:11.399694+00:00
-- url     : https://prove2.me/submissions/685ac162-9c12-49b3-a82d-98ce2b12d501

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Theorems.hex_cf.hex_1d.Thm_SquareMaximality_ClosedWalk_tsum_boundaryCentralCoeff_odd
section
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
private lemma closedForm_endpoint_average :
    (centralLogClosedForm 1 + centralLogClosedForm (-1)) / 2 =
      Real.log (4 / (1 + Real.sqrt 2)) := by
  rw [centralLogClosedForm, centralLogClosedForm]
  norm_num only [Real.sqrt_zero, add_zero, neg_neg]
  rw [Real.log_div, Real.log_div, Real.log_div, Real.log_one]
  all_goals try norm_num
  all_goals try positivity
  have hlog4 : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hlog4]
  ring
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    (∑' n : ℕ, boundaryCentralCoeff (2 * n + 1)) =
      Real.log (4 / (1 + Real.sqrt 2)) :=
  tsum_boundaryCentralCoeff_odd.trans closedForm_endpoint_average
end SquareMaximality.ClosedWalk
