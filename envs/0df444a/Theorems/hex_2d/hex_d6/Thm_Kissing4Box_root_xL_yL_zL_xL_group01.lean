-- Prove2me | Theorems.hex_2d.hex_d6.Thm_Kissing4Box_root_xL_yL_zL_xL_group01
-- name    : Kissing4Box_root_xL_yL_zL_xL.group01
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:25:17.18628+00:00
-- url     : https://prove2.me/theorems/2dd69ef9-7a8b-5728-8e99-65fc8e03bebc
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 1
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 1. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem Kissing4Box_root_xL_yL_zL_xL.group01 :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).1 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 t_root0 = true) ∧
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).2 = poly_root1) ∧
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 = gram_root1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1 .z).1 (bisectPair rootGramDegree gram_root1 .z).1 t_root1s0 = true) := by sorry
