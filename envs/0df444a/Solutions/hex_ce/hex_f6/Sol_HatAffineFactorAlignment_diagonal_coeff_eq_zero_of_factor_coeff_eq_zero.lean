-- Prove2me | solution 1 for HatAffineFactorAlignment.diagonal_coeff_eq_zero_of_factor_coeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T09:15:04.265817+00:00
-- url     : https://prove2.me/submissions/cb456fd4-5c52-49f4-a353-52ca95a846f8

import Definitions.hex_14.hex_97.Def_HatAffineGenericCore_G3A
import Definitions.hex_f0.hex_f0.Def_HatAffineFactorAlignment_FactorShape
import Theorems.hex_f1.hex_cd.Thm_HatAffineFactorAlignment_eval_diagonal_eq_zero_of_dvd
import Theorems.hex_1d.hex_68.Thm_HatAffineGenericCore_eval_diagonalForm
import Theorems.hex_88.hex_6a.Thm_HatAffineGenericCore_eval_linearForm
import Theorems.hex_46.hex_a2.Thm_HatAffineGenericCore_mem_coeffSupport
attribute [local simp] HatAffineGenericCore.mem_coeffSupport



set_option autoImplicit true
open scoped BigOperators
open HatAffineFactorAlignment
universe u
open Finset
open MvPolynomial
open HatAffineGenericCore
namespace HatAffineFactorAlignment
theorem _root_.solution
    {K : Type u} [Field K] [Fintype K] {m : Nat}
    (hq : 3 ≤ Fintype.card K)
    (a lambda : Fin m → K)
    (hdiv : linearForm a ∣ diagonalForm lambda)
    (r : Fin m) (har : a r = 0) :
    lambda r = 0 := by
  classical
  let y : Fin m → K := fun j => if j = r then 1 else 0
  have hLy : MvPolynomial.eval y (linearForm a) = 0 := by
    rw [eval_linearForm]
    simp [y, har]
  have hDy := eval_diagonal_eq_zero_of_dvd hdiv hLy
  rw [eval_diagonalForm] at hDy
  have hn : Fintype.card K - 1 ≠ 0 := by omega
  simpa [y, hn] using hDy
end HatAffineFactorAlignment
