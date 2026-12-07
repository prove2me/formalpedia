-- Prove2me | solution 2 for QECCertificates.lp2HZ_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:58.713224+00:00
-- url     : https://prove2.me/submissions/63dd8e72-379b-4459-9539-42063c3c112a

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_ca.hex_13.Def_LeanPool_QECCertificates_GF2_LiftedProduct
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {G : Type*} [Group G]
theorem solution (a b : G → ZMod 2) (σ τ : G) :
    lp2HZ a b σ (Sum.inl τ) = rightMulMat b τ σ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
