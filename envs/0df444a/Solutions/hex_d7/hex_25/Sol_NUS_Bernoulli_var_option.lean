-- Prove2me | solution 1 for NUS.Bernoulli.var_option
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:40:38.74051+00:00
-- url     : https://prove2.me/submissions/fe3ca23e-033d-4772-9ec2-ba29fbf3fc50

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_8f.hex_7a.Thm_NUS_Bernoulli_expect_option
import Theorems.hex_ab.hex_32.Thm_NUS_Bernoulli_var_eq_expect_sq_sub

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {i : Type*} [Fintype i] [DecidableEq i] [DecidableEq (Option i)]
    (θ : ℝ) (F : (Option i → Bool) → ℝ) :
    var θ F =
      θ * var θ (fun a : i → Bool => F (optionOutcome true a))
      + (1 - θ) * var θ (fun a : i → Bool => F (optionOutcome false a))
      + θ * (1 - θ) *
        (expect θ (fun a : i → Bool => F (optionOutcome true a))
          - expect θ (fun a : i → Bool => F (optionOutcome false a))) ^ 2 := by
  rw [var_eq_expect_sq_sub, expect_option, expect_option,
    var_eq_expect_sq_sub, var_eq_expect_sq_sub]
  ring
end NUS.Bernoulli
