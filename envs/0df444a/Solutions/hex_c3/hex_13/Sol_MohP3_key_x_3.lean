-- Prove2me | solution 1 for MohP3.key_x_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:14:26.821798+00:00
-- url     : https://prove2.me/submissions/e52cbb31-4640-4a21-bf85-02fe0113f932

module
public import Definitions.hex_48.hex_77.Def_MohP3_Certificate
public import Definitions.hex_21.hex_7c.Def_MohP3_Closure
public import Theorems.hex_0e.hex_3f.Thm_MohP3_iota_X
public import Theorems.hex_fa.hex_a7.Thm_MohP3_iota_C
public import Theorems.hex_53.hex_c0.Thm_MohP3_iota_ofNat
public import Theorems.hex_ef.hex_76.Thm_MohP3_Gen_mem_P_of_eq
public import Theorems.hex_5a.hex_d6.Thm_MohP3_mem_P_of_eq
public import Theorems.hex_16.hex_a8.Thm_MohP3_rho_C
public import Theorems.hex_d6.hex_c4.Thm_MohP3_rho_x
public import Theorems.hex_32.hex_0d.Thm_MohP3_rho_y
public import Theorems.hex_23.hex_3e.Thm_MohP3_rho_z
attribute [local simp] MohP3.rho_C
attribute [local simp] MohP3.rho_x
attribute [local simp] MohP3.rho_y
attribute [local simp] MohP3.rho_z


attribute [local simp] MohP3.iota_X
attribute [local simp] MohP3.iota_C
attribute [local simp] MohP3.iota_ofNat

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
namespace MohP3
theorem _root_.solution : (18 : R) * (x * hh 3) - ∑ j, iota (QX 3 j) * hh j ∈ P :=
  mem_P_of_eq (c1 := 0) (c2 := 0) (c3 := 0) (c4 := 0) (by
    simp only [hh, QX, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, iota_X, iota_ofNat, map_mul, map_pow, map_zero,
      f1, f2, f3, f4]
    ring)
end MohP3
