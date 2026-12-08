-- Prove2me | solution 2 for QECCertificates.weight_eq_hammingNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:31:03.733297+00:00
-- url     : https://prove2.me/submissions/119b1586-fd5e-42f4-8f83-cfa244059fcd

module
public import Definitions.hex_34.hex_8b.Def_LeanPool_QECCertificates_RowspaceKernel
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (v : Vec n) : (support v).card = hammingNorm v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
