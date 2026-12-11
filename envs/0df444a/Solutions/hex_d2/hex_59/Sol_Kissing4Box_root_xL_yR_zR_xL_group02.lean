-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group02
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:26:04.426772+00:00
-- url     : https://prove2.me/submissions/4e96c425-a918-42cf-9064-430e2c13eea2

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0s0 .z).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 .z).1 .y).1 .z).2 t_root0s0s0s1 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .y).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 .z).1 .y).2 t_root0s0s1 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0 .z).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 .z).2 t_root0s1 = true) ∧
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).2 = poly_root1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
