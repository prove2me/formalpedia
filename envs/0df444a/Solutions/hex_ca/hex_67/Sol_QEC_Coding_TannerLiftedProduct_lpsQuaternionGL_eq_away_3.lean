-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsQuaternionGL_eq_away
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:32:55.631324+00:00
-- url     : https://prove2.me/submissions/7fe4a1cd-bc03-4b89-abfc-a4d7c4d2568d

import Definitions.hex_ef.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSQuaternionRing
import Definitions.hex_a0.hex_09.Def_QEC_Coding_ExpanderCodes_LPSQuaternionReduction
set_option autoImplicit false
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
variable {p : ℕ}
theorem solution
    (a : LPSResiduePrime p) (t : LPSQuaternion) (ht : t.norm = p) :
    lpsQuaternionGL a t ht =
      lpsQuaternionAwayGL a.q (lpsQuaternionAwayElement a t ht) := by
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
  | (try unfold lpsQuaternionGL; try unfold lpsQuaternionAwayGL; try unfold a.q; first | rfl | ring | abel | norm_num | simp_all | grind)
