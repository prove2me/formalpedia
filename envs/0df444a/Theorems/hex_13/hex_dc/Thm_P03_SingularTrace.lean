-- Prove2me | Theorems.hex_13.hex_dc.Thm_P03_SingularTrace
-- name    : P03_SingularTrace
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:44:13.748969+00:00
-- url     : https://prove2.me/theorems/13dc9762-04b5-5780-8721-6b8392e72bba
-- title:
--   Odd sums of binary two-by-two matrices singular before and after adding the identity are nonzero
-- statement:
--   Let M be a 2×2 matrix over F₂. If M and M+I both have determinant zero, then M has trace one. For any finite list of matrices satisfying this condition individually, the sum has trace one if and only if the list length is odd. Consequently every such odd-length sum is nonzero. In particular, for any three such matrices X,Y,Z, the sum (X+Y)+Z is not the zero matrix.
-- source:
--   The normalized three-matrix trace argument from P03, extended by induction to arbitrary finite lists with repetitions allowed.

import Definitions.hex_b7.hex_b4.Def_P03_SingularTraceModel

theorem P03_SingularTrace : P13A.P03.SingularTraceStatement := by sorry
