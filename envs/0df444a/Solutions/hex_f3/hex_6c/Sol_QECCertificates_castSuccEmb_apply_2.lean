-- Prove2me | solution 2 for QECCertificates.castSuccEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.398986+00:00
-- url     : https://prove2.me/submissions/e33bea4b-d76c-4681-a08b-1f1eef87e399

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (i : Fin n) : Fin.castSuccEmb i = i.castSucc := by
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
  | (try unfold Fin.castSuccEmb; try unfold i.castSucc; first | rfl | simp_all | ring | omega | grind | aesop)
