-- Prove2me | solution 3 for LateralTheory.E.LeafLinePf.sec_pr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:11.608897+00:00
-- url     : https://prove2.me/submissions/62bc2bed-adfd-432e-9a7a-079f1805b82e

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf
theorem solution : sec ≫ PGL.pr 1 = 𝟙 (ofCat (glCat 1)) := by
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
  | (try unfold sec; try unfold PGL.pr; try unfold ofCat; first | rfl | ring | abel | norm_num | simp_all | grind)
