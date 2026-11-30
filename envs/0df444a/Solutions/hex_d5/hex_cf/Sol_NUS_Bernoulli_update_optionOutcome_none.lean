-- Prove2me | solution 1 for NUS.Bernoulli.update_optionOutcome_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:20:14.880207+00:00
-- url     : https://prove2.me/submissions/45eaf1bc-bf17-4dff-813f-395361a65ab2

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
theorem _root_.solution {i : Type*} [DecidableEq i] [DecidableEq (Option i)]
    (b : Bool) (a : i → Bool) :
    Function.update (optionOutcome b a) none false = optionOutcome false a := by
  funext t
  cases t <;> simp [Function.update, optionOutcome]
end NUS.Bernoulli
