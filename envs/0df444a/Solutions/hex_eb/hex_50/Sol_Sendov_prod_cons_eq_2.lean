-- Prove2me | solution 2 for Sendov.prod_cons_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:57.446886+00:00
-- url     : https://prove2.me/submissions/4f71a659-3559-40d6-beb2-b75f2f79fad4

import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
set_option autoImplicit false
open Sendov
open Polynomial Multiset
variable {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]}
theorem solution (a : ℂ) (z : Multiset ℂ) :
    (X - C a) * (z.map (fun w => X - C w)).prod
      = ((a ::ₘ z).map (fun w => X - C w)).prod := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
