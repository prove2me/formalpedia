-- Prove2me | solution 2 for QECCertificates.get_append_singleton_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:12:45.709533+00:00
-- url     : https://prove2.me/submissions/18eeac70-c5a4-457a-a2ae-2d0414dfd6cf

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
