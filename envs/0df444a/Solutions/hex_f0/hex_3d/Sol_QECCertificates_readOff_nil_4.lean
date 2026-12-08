-- Prove2me | solution 4 for QECCertificates.readOff_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:03.867405+00:00
-- url     : https://prove2.me/submissions/3a8871e9-19e3-486c-8bf0-ed74600ad0b5

module
public import Definitions.hex_17.hex_a1.Def_LeanPool_QECCertificates_GF2_RankCertificate
public import Definitions.hex_e4.hex_c7.Def_LeanPool_QECCertificates_GF2_Canonical
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (w : Vec n) : readOff ([] : List (PivRow n)) w = 0 := by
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
  | (try unfold PivRow; first | rfl | simp_all | ring | omega | grind | aesop)
