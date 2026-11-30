-- Prove2me | solution 1 for NRR.FiniteGenericPerturbation.determinantPath_ne_zero_of_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:24.614989+00:00
-- url     : https://prove2.me/submissions/4b7ac56a-19a7-4f95-990e-14c63183d12f

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
attribute [local simp] NRR.FiniteGenericPerturbation.eval_one_determinantPath

set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]
namespace NRR.FiniteGenericPerturbation
theorem _root_.solution
    (A B : Matrix n n Real) (hB : Matrix.det B ≠ 0) :
    determinantPath A B ≠ 0 := by
  intro hzero
  have hdet : Matrix.det B = 0 := by
    rw [← eval_one_determinantPath A B, hzero]
    simp
  exact hB hdet
end NRR.FiniteGenericPerturbation
