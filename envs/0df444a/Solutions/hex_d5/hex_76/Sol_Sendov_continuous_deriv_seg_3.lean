-- Prove2me | solution 3 for Sendov.continuous_deriv_seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:39:56.581588+00:00
-- url     : https://prove2.me/submissions/4066e08a-e3df-4ebb-ad4f-046fabfc0e2e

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
