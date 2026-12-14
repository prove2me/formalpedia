-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xR.group01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:30.138776+00:00
-- url     : https://prove2.me/submissions/e5a546d0-147b-4d3b-815b-19da789863e3

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).1 = poly_root0) ∧
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 = gram_root0) ∧
  ((bisectPair rootPolyDegree poly_root0 .y).1 = poly_root0s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root0 .y).1 .z).1 t_root0s0s0 = true) := by
  first | rfl | decide
