-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group06_fact4
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:03.686029+00:00
-- url     : https://prove2.me/submissions/e7c7b19e-b212-4b07-ae1d-9ebfa2919a03

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  ((bisectPair rootGramDegree gram_root1s1s1s1s1 .y).2 = gram_root1s1s1s1s1s1) := by
  decide +kernel

#print axioms solution
