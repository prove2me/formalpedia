-- Prove2me | solution 1 for GlobalTheory.summable_shell_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:34:04.163314+00:00
-- url     : https://prove2.me/submissions/69f7b799-1e64-4f22-b9b9-299324798d23

import Mathlib
import Definitions.hex_e6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (D : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ (D + 1) / 2 ^ k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (D + 1) (r := (1 / 2 : ℝ))
    (by norm_num)
  have h2 := (summable_nat_add_iff 2).mpr h
  have h3 := h2.mul_left 4
  refine h3.congr ?_
  intro k
  push_cast
  simp only [one_div, inv_pow]
  field_simp
  ring
end GlobalTheory
