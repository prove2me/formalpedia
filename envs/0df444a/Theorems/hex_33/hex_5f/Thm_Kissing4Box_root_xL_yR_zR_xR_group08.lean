-- Prove2me | Theorems.hex_33.hex_5f.Thm_Kissing4Box_root_xL_yR_zR_xR_group08
-- name    : Kissing4Box_root_xL_yR_zR_xR.group08
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:26:34.35029+00:00
-- url     : https://prove2.me/theorems/335f8684-3a06-5f4b-b23a-9c8f024c1d49
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 8
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 8. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem Kissing4Box_root_xL_yR_zR_xR.group08 :
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1 .z).2 = poly_root0s1s1s1s1s0s1s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1 .z).2 = gram_root0s1s1s1s1s0s1s1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1 .y).1 t_root0s1s1s1s1s0s1s1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1 .y).2 = poly_root0s1s1s1s1s0s1s1s1s1s1) := by sorry
