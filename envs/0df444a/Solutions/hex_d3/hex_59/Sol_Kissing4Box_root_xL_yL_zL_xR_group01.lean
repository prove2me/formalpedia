-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xR.group01
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:39.327988+00:00
-- url     : https://prove2.me/submissions/051ade25-1a65-497a-bd11-d62eb6e88ef1

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).1 = poly_root0) ∧
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 = gram_root0) ∧
  ((bisectPair rootPolyDegree poly_root0 .x).1 = poly_root0s0) ∧
  ((bisectPair rootGramDegree gram_root0 .x).1 = gram_root0s0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
