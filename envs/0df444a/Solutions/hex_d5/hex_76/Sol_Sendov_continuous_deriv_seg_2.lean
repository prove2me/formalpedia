-- Prove2me | solution 2 for Sendov.continuous_deriv_seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:53:37.330745+00:00
-- url     : https://prove2.me/submissions/24ea857e-9356-4568-9594-0fb5c6caf41e

import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
set_option autoImplicit false
open Sendov
open Polynomial Multiset
variable {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]}
open MeasureTheory
theorem solution (p : ℂ[X]) (a w : ℂ) :
    Continuous fun t : ℝ => (derivative p).eval (a + (t : ℂ) * (w - a)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
