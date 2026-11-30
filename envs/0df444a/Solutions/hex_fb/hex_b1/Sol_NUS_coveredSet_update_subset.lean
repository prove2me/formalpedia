-- Prove2me | solution 1 for NUS.coveredSet_update_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:10:17.977911+00:00
-- url     : https://prove2.me/submissions/7262727b-b4b9-4c50-81fb-8bfac409eb1a

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_e5.hex_58.Thm_NUS_mem_coveredSet
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution (R : Finset (Configuration V)) (σ ω : V → Bool) (u : V) :
    coveredSet R σ (Function.update ω u false) ⊆ coveredSet R σ ω := by
  intro v hv
  obtain ⟨h1, w, hw, hww⟩ := mem_coveredSet.mp hv
  refine mem_coveredSet.mpr ⟨h1, w, hw, ?_⟩
  by_cases h : w = u
  · subst h
    rw [Function.update_self] at hww
    simp at hww
  · rwa [Function.update_of_ne h] at hww
end NUS
