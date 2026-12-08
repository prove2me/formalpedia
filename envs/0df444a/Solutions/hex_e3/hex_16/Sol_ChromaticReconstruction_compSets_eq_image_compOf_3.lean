-- Prove2me | solution 3 for ChromaticReconstruction.compSets_eq_image_compOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:17.583559+00:00
-- url     : https://prove2.me/submissions/2217c121-ffa3-4394-9b11-124f3522ab3d

import Definitions.hex_ba.hex_e4.Def_RequestProject_CompStructure
import Definitions.hex_8b.hex_a9.Def_RequestProject_Forest
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
variable {V : Type*} [Fintype V]
theorem solution (A : Set (Sym2 V)) : compSets A = univ.image (compOf A) := by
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
  | (try unfold compSets; try unfold univ.image; try unfold compOf; first | rfl | ring | abel | norm_num | simp_all | grind)
