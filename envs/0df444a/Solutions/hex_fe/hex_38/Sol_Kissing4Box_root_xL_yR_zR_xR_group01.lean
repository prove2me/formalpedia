-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group01
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:26:37.989687+00:00
-- url     : https://prove2.me/submissions/f123bfc7-2b7a-40f9-9387-2e69838635eb

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).1 = poly_root0) ∧
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 = gram_root0) ∧
  ((bisectPair rootPolyDegree poly_root0 .y).1 = poly_root0s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root0 .y).1 .z).1 t_root0s0s0 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
