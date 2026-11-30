-- Prove2me | solution 1 for MohP3.Wt.dd_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:21:45.170462+00:00
-- url     : https://prove2.me/submissions/671c8870-eac2-4c2e-9859-74b1e61afd6e

module
public import Mathlib
public import Definitions.hex_46.hex_32.Def_MohP3_Order
public import Theorems.hex_69.hex_c0.Thm_MohP3_Wt_dd_apply_zero
public import Theorems.hex_93.hex_5b.Thm_MohP3_Wt_dd_apply_one
public import Theorems.hex_e0.hex_d2.Thm_MohP3_Wt_dd_apply_two
public import Theorems.hex_21.hex_50.Thm_MohP3_Wt_wt_dd
attribute [local simp] MohP3.Wt.dd_apply_zero
attribute [local simp] MohP3.Wt.dd_apply_one
attribute [local simp] MohP3.Wt.dd_apply_two
attribute [local simp] MohP3.Wt.wt_dd

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPowerSeries
open MohP3 MohP3.Wt
variable {k : Type*} [CommRing k]
namespace MohP3.Wt
theorem _root_.solution (d : Fin 3 →₀ ℕ) : dd (d 0) (d 1) (d 2) = d := by
  ext i
  fin_cases i <;> simp
end MohP3.Wt
