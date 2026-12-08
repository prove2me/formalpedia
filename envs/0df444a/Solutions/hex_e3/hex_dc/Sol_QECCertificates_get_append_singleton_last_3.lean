-- Prove2me | solution 3 for QECCertificates.get_append_singleton_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:48:42.035868+00:00
-- url     : https://prove2.me/submissions/0126f087-6392-43cb-afc0-ee03ca7202d7

module
public import Definitions.hex_17.hex_a1.Def_LeanPool_QECCertificates_GF2_RankCertificate
public import Definitions.hex_26.hex_56.Def_LeanPool_QECCertificates_GF2_RankEchelon
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (D : List (PivRow n)) (x : PivRow n) :
    (D ++ [x]).get ⟨D.length, by have h := length_append_singleton D x; omega⟩ = x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold length_append_singleton; try unfold omega; first | rfl | ring | abel | norm_num | simp_all | grind)
