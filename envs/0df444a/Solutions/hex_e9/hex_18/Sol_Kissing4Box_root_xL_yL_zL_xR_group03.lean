-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xR.group03
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:40.52585+00:00
-- url     : https://prove2.me/submissions/87e9253d-1474-420b-a6c3-a9257460aa7b

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root1 .z).1 = poly_root1s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s0 .y).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).1 .y).1 t_root1s0s0 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s0 .y).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).1 .y).2 t_root1s0s1 = true) ∧
  ((bisectPair rootPolyDegree poly_root1 .z).2 = poly_root1s1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
