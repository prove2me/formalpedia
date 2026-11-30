-- Prove2me | solution 1 for QECCertificates.hgpHX_mulVec_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T11:53:11.504284+00:00
-- url     : https://prove2.me/submissions/b2b7d024-68b7-4461-97c7-3f90570c425a

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_d1.hex_0c.Def_LeanPool_QECCertificates_GF2_HGPCompression
public import Theorems.hex_f6.hex_ee.Thm_QECCertificates_blockL_apply
public import Theorems.hex_bf.hex_c8.Thm_QECCertificates_blockR_apply
public import Theorems.hex_55.hex_a7.Thm_QECCertificates_hgpHX_mulVec_apply
public import Theorems.hex_13.hex_63.Thm_QECCertificates_addSmul_apply
public import Theorems.hex_4f.hex_3f.Thm_QECCertificates_add_eq_zero_iff_eq
public import Theorems.hex_eb.hex_9b.Thm_QECCertificates_add_self
public import Theorems.hex_43.hex_7a.Thm_QECCertificates_mem_support
attribute [local simp] QECCertificates.addSmul_apply
attribute [local simp] QECCertificates.add_self
attribute [local simp] QECCertificates.mem_support


attribute [local simp] QECCertificates.blockL_apply
attribute [local simp] QECCertificates.blockR_apply

set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open _root_.Matrix
open scoped BigOperators
variable {r₁ n₁ r₂ n₂ : ℕ}
namespace QECCertificates
theorem _root_.solution (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    hgpHX H₁ H₂ *ᵥ v = 0 ↔ H₁ * blockL v = blockR v * H₂ := by
  constructor
  · intro hv
    funext i j
    have h := congrFun hv (i, j)
    rw [hgpHX_mulVec_apply] at h
    simp only [Pi.zero_apply] at h
    exact (add_eq_zero_iff_eq _ _).mp h
  · intro hcomp
    funext x
    obtain ⟨i, j⟩ := x
    rw [hgpHX_mulVec_apply, hcomp]
    simp only [Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
end QECCertificates
