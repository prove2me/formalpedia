-- Prove2me | solution 2 for Kissing4Box_root_xL_yL_zL_xR.group03
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:31.425989+00:00
-- url     : https://prove2.me/submissions/33bc1da5-de62-4701-8720-6e408bfc8992

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ((bisectPair rootPolyDegree poly_root1 .z).1 = poly_root1s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s0 .y).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).1 .y).1 t_root1s0s0 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s0 .y).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).1 .y).2 t_root1s0s1 = true) ∧
  ((bisectPair rootPolyDegree poly_root1 .z).2 = poly_root1s1) := by
  first | rfl | decide
