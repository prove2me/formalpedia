-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group10
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:42:38.16562+00:00
-- url     : https://prove2.me/submissions/973502ee-1b95-49a7-a09c-6ad7284e6ce8

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
import Theorems.hex_f7.hex_53.Thm_Kissing4Box_root_xL_yR_zR_xR_group10_fact1
import Theorems.hex_ad.hex_ab.Thm_Kissing4Box_root_xL_yR_zR_xR_group10_fact2
import Theorems.hex_94.hex_32.Thm_Kissing4Box_root_xL_yR_zR_xR_group10_fact3
import Theorems.hex_93.hex_80.Thm_Kissing4Box_root_xL_yR_zR_xR_group10_fact4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1 .x).1 = poly_root0s1s1s1s1s0s1s1s1s1s1s1s0) ∧
  ((bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1 .x).1 = gram_root0s1s1s1s1s0s1s1s1s1s1s1s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).1 t_root0s1s1s1s1s0s1s1s1s1s1s1s0s0 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).2 t_root0s1s1s1s1s0s1s1s1s1s1s1s0s1 = true) := by
  exact ⟨Kissing4Box_root_xL_yR_zR_xR.group10_fact1, Kissing4Box_root_xL_yR_zR_xR.group10_fact2, Kissing4Box_root_xL_yR_zR_xR.group10_fact3, Kissing4Box_root_xL_yR_zR_xR.group10_fact4⟩

#print axioms solution
