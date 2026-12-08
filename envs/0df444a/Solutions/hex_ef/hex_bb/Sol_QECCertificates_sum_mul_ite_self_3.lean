-- Prove2me | solution 3 for QECCertificates.sum_mul_ite_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:39.927905+00:00
-- url     : https://prove2.me/submissions/6b133b58-2be8-43a5-8f99-dce15c34c6f2

module
public import Definitions.hex_16.hex_ed.Def_LeanPool_QECCertificates_GF2_RowReduce
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (u : Vec n) (a : Fin n) :
    ∑ i, u i * (if i = a then (1 : ZMod 2) else 0) = u a := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold ZMod; first | rfl | simp_all | ring | omega | grind | aesop)
