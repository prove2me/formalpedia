-- Prove2me | solution 2 for Sendov.prod_map_mul_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:48:50.146483+00:00
-- url     : https://prove2.me/submissions/655609b0-8916-4a1b-bb2a-85182ffb0220

import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
set_option autoImplicit false
open Sendov
open Polynomial Multiset
variable {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]}
theorem solution (b : ℂ) (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map (fun v => b * f v)).prod = b ^ (Multiset.card s) * (s.map f).prod := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
