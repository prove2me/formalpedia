-- Prove2me | Theorems.hex_2b.hex_93.Thm_NRR_AffineSubdivisionDeterminant_stepVertexMatrix_eq
-- name    : NRR.AffineSubdivisionDeterminant.stepVertexMatrix_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:25.927873+00:00
-- url     : https://prove2.me/theorems/2b93cf06-d1a8-5717-8c8f-4c7aea728a7f
-- title:
--   Affine Subdivision Determinant: step Vertex Matrix eq
-- statement:
--   Factorization of a one-step vertex matrix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L27-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L27-L60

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

theorem NRR.AffineSubdivisionDeterminant.stepVertexMatrix_eq
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1))) :
    stepVertexMatrix n pi = Equiv.Perm.permMatrix Real pi.symm * prefixAverageMatrix n := by sorry
