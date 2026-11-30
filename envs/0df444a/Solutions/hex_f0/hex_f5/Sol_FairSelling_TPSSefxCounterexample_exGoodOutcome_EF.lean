-- Prove2me | solution 1 for FairSelling.TPSSefxCounterexample.exGoodOutcome_EF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:39:56.998992+00:00
-- url     : https://prove2.me/submissions/ba38f3a8-1025-443b-87cd-f0bcddc400a0

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_35.hex_7f.Def_RequestProject_TPSSefxExamples
import Theorems.hex_a9.hex_8f.Thm_FairSelling_TPSSefxCounterexample_exv_zero
import Theorems.hex_c7.hex_10.Thm_FairSelling_TPSSefxCounterexample_exv_one
import Theorems.hex_10.hex_86.Thm_FairSelling_TPSSefxCounterexample_exv_two
import Theorems.hex_6b.hex_34.Thm_FairSelling_TPSSefxCounterexample_exv_three
import Theorems.hex_22.hex_03.Thm_FairSelling_TPSSefxCounterexample_exp_zero
import Theorems.hex_b6.hex_44.Thm_FairSelling_TPSSefxCounterexample_exp_one
import Theorems.hex_62.hex_cd.Thm_FairSelling_TPSSefxCounterexample_exp_two
import Theorems.hex_4b.hex_8f.Thm_FairSelling_TPSSefxCounterexample_exp_three
import Theorems.hex_a8.hex_a8.Thm_FairSelling_TPSSefxCounterexample_sum23
attribute [local simp] FairSelling.TPSSefxCounterexample.exv_zero
attribute [local simp] FairSelling.TPSSefxCounterexample.exv_one
attribute [local simp] FairSelling.TPSSefxCounterexample.exv_two
attribute [local simp] FairSelling.TPSSefxCounterexample.exv_three
attribute [local simp] FairSelling.TPSSefxCounterexample.exp_zero
attribute [local simp] FairSelling.TPSSefxCounterexample.exp_one
attribute [local simp] FairSelling.TPSSefxCounterexample.exp_two
attribute [local simp] FairSelling.TPSSefxCounterexample.exp_three

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.TPSSefxCounterexample
namespace FairSelling.TPSSefxCounterexample
theorem _root_.solution : EF exV exp exGoodOutcome := by
  intro i j
  have h0 : vbarSum (exV i) exp (exGoodOutcome.kept 0) + exGoodOutcome.money 0 = 30 := by
    show (∑ g ∈ ({1} : Finset Gd), vbar exv exp g) + 12 = 30
    unfold vbar
    norm_num [exv_one, exp_one]
  have h1 : vbarSum (exV i) exp (exGoodOutcome.kept 1) + exGoodOutcome.money 1 = 30 := by
    show (∑ g ∈ ({2, 3} : Finset Gd), vbar exv exp g) + 6 = 30
    rw [sum23]
    unfold vbar
    norm_num [exv_two, exv_three, exp_two, exp_three]
  fin_cases j <;> fin_cases i <;> simp_all
end FairSelling.TPSSefxCounterexample
