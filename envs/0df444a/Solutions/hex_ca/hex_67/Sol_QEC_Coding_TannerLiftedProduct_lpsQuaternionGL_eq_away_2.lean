-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsQuaternionGL_eq_away
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:39:31.288489+00:00
-- url     : https://prove2.me/submissions/09afefdf-8c81-4f74-a557-ad04b291dd62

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
