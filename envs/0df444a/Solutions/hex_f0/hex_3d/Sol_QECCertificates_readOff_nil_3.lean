-- Prove2me | solution 3 for QECCertificates.readOff_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:00.71853+00:00
-- url     : https://prove2.me/submissions/aabf7513-1897-49f6-81f8-0f53c274e01d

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
