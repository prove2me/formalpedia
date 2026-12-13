-- Prove2me | solution 2 for QECCertificates.blockL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.989129+00:00
-- url     : https://prove2.me/submissions/b829130d-b978-4906-8cf4-3ec5ee341389

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_d1.hex_0c.Def_LeanPool_QECCertificates_GF2_HGPCompression
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open _root_.Matrix
open scoped BigOperators
variable {r₁ n₁ r₂ n₂ : ℕ}
theorem solution (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2)
    (a : Fin n₁) (b : Fin n₂) : blockL v a b = v (Sum.inl (a, b)) := by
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
  | (try unfold blockL; try unfold Sum.inl; first | rfl | simp_all | ring | omega | grind | aesop)
