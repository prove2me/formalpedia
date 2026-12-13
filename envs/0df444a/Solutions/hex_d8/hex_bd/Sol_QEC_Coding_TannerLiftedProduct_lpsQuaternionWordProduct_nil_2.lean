-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsQuaternionWordProduct_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:26.832623+00:00
-- url     : https://prove2.me/submissions/ec1cc749-dc1b-45b2-af8f-fda3c51b6248

import Mathlib
import Definitions.hex_0f.hex_52.Def_QEC_Coding_ExpanderCodes_LPSHeckeCorrespondence
import Definitions.hex_af.hex_73.Def_QEC_Coding_ExpanderCodes_LPSTraceQuadraticForm
import Definitions.hex_14.hex_bb.Def_QEC_Coding_ExpanderCodes_LPSQuaternionWord
set_option autoImplicit false
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
variable {p : ℕ}
theorem solution :
    lpsQuaternionWordProduct ([] : List (LPSGeneratorIndex p)) = 1 := by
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
  | (try unfold LPSGeneratorIndex; first | rfl | simp_all | ring | omega | grind | aesop)
