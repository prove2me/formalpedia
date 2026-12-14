-- Prove2me | solution 2 for QECCertificates.sympWord_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:09.783124+00:00
-- url     : https://prove2.me/submissions/0e0a9d07-3491-46e8-857b-1a5d7b2de068

module
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_da.hex_30.Def_LeanPool_QECCertificates_Pauli_Expr
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (w : PauliWord n) : (sympWord w).1 = fun i => (Pauli.symp (w i)).1 := by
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
  | (try unfold sympWord; try unfold Pauli.symp; first | rfl | simp_all | ring | omega | grind | aesop)
