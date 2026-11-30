-- Prove2me | solution 1 for NUS.Bernoulli.sum_wt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:38:37.027787+00:00
-- url     : https://prove2.me/submissions/9a476761-0866-4d15-a14a-d93c4455346c

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) : ∑ ω : ι → Bool, wt θ ω = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    fun _ b => if b then θ else 1 - θ
  rw [Fintype.piFinset_univ] at h
  unfold wt
  rw [← h]
  simp
end NUS.Bernoulli
