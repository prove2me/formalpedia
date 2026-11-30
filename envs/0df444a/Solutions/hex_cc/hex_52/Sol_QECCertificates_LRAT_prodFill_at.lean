-- Prove2me | solution 1 for QECCertificates.LRAT.prodFill_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T11:58:45.40303+00:00
-- url     : https://prove2.me/submissions/37d76441-5299-40f2-857d-513b5628cf20

module
public import Definitions.hex_1f.hex_1b.Def_LeanPool_QECCertificates_Reflect_Encode
public import Definitions.hex_ac.hex_91.Def_LeanPool_QECCertificates_Reflect_Complete
public import Theorems.hex_b4.hex_9d.Thm_QECCertificates_LRAT_cntS_nil
public import Theorems.hex_08.hex_b3.Thm_QECCertificates_LRAT_dotS_cons
public import Theorems.hex_03.hex_ee.Thm_QECCertificates_LRAT_dotS_nil
attribute [local simp] QECCertificates.LRAT.cntS_nil
attribute [local simp] QECCertificates.LRAT.dotS_cons
attribute [local simp] QECCertificates.LRAT.dotS_nil



set_option autoImplicit true
@[expose] public section
public section
open QECCertificates QECCertificates.LRAT
namespace QECCertificates.LRAT
theorem _root_.solution (σ : Assign) (c n j : Nat) (hj : j < n) :
    prodFill σ c n (c + j) = (σ j && σ (n + j)) := by
  have hsub : (c + j) - c = j := by omega
  simp only [prodFill, hsub]
  rw [if_pos (by omega : c ≤ c + j ∧ c + j < c + n)]
end QECCertificates.LRAT
