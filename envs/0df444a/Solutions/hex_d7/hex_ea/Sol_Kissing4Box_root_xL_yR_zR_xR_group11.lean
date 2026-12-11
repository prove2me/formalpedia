-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group11
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:26:44.375011+00:00
-- url     : https://prove2.me/submissions/617cf310-3682-4ac3-8b91-4e26be8a77a1

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1 .x).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1 .x).2 t_root0s1s1s1s1s0s1s1s1s1s1s1s1 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1 .x).2 (bisectPair rootGramDegree gram_root0s1s1s1s1 .x).2 t_root0s1s1s1s1s1 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).2 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).2 t_root1 = true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
