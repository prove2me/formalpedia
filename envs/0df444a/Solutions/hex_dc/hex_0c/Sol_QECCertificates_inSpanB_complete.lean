-- Prove2me | solution 1 for QECCertificates.inSpanB_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:13:10.998159+00:00
-- url     : https://prove2.me/submissions/28759819-4f8c-44d8-b486-21a402819dad

module
public import Definitions.hex_16.hex_ed.Def_LeanPool_QECCertificates_GF2_RowReduce
public import Definitions.hex_34.hex_8b.Def_LeanPool_QECCertificates_RowspaceKernel
public import Definitions.hex_c1.hex_5f.Def_LeanPool_QECCertificates_GF2_Membership
public import Theorems.hex_0a.hex_8b.Thm_QECCertificates_reduceAgainst_eq_zero_of_mem_spanL
public import Theorems.hex_5d.hex_f7.Thm_QECCertificates_isReduced_rowReduce
public import Theorems.hex_54.hex_8d.Thm_QECCertificates_spanL_rowReduce


set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
namespace QECCertificates
theorem _root_.solution {L : List (Vec n)} {v : Vec n} (hv : v ∈ spanL L) :
    inSpanB L v = true := by
  unfold inSpanB
  rw [decide_eq_true_eq]
  exact reduceAgainst_eq_zero_of_mem_spanL (isReduced_rowReduce L) (by rwa [spanL_rowReduce])
end QECCertificates
