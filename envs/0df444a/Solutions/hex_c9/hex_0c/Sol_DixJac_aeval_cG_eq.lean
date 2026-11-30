-- Prove2me | solution 1 for DixJac.aeval_cG_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:23:50.92003+00:00
-- url     : https://prove2.me/submissions/84b0d371-42f7-4b87-971d-30e95fc0ac25

module
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.nf_monomial
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply



set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial WeylAlgebra JacobianConjecture
open DixJac
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]
namespace DixJac
theorem _root_.solution :
    (cG (K := K)).aeval ![1, 0, (1 : K)] = (cG (K := K)).aeval ![0, 3, -71] := by
  funext i
  fin_cases i <;> (simp [cG, MvPolynomial.RegularFunction.aeval]; try norm_num)
end DixJac
