-- Prove2me | Theorems.hex_26.hex_4b.Thm_Kissing4Box_root_xL_yL_zL_xL_group04_fact2
-- name    : Kissing4Box_root_xL_yL_zL_xL.group04_fact2
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:32:51.210602+00:00
-- url     : https://prove2.me/theorems/264ba8d5-8305-550c-9ffa-92a0bfb65d1d
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 4, exact check 2
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 4. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem Kissing4Box_root_xL_yL_zL_xL.group04_fact2 :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s0 .x).1 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root1s1s1s1 .y).1 .x).1 t_root1s1s1s1s0s0 = true) := by sorry
