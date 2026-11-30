-- Prove2me | Theorems.hex_20.hex_2a.Thm_NRR_AffineSubdivisionDeterminant_det_stepVertexMatrix_ne_zero
-- name    : NRR.AffineSubdivisionDeterminant.det_stepVertexMatrix_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:50.196588+00:00
-- url     : https://prove2.me/theorems/202ae552-74ba-5416-add9-ce7a36bd7f99
-- title:
--   Affine Subdivision Determinant: det step Vertex Matrix ne zero
-- statement:
--   One barycentric subdivision simplex is nondegenerate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L77-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L77-L87

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
set_option autoImplicit true
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open NRR
open NRR.AffineSubdivisionDeterminant
set_option linter.deprecated false

theorem NRR.AffineSubdivisionDeterminant.det_stepVertexMatrix_ne_zero
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1))) :
    Matrix.det (stepVertexMatrix n pi) ≠ 0 := by sorry
