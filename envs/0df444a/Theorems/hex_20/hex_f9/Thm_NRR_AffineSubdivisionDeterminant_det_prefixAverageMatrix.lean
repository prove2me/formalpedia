-- Prove2me | Theorems.hex_20.hex_f9.Thm_NRR_AffineSubdivisionDeterminant_det_prefixAverageMatrix
-- name    : NRR.AffineSubdivisionDeterminant.det_prefixAverageMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:43.709034+00:00
-- url     : https://prove2.me/theorems/20f97aab-9338-5ad9-886c-e8dc71d3a1be
-- title:
--   Affine Subdivision Determinant: det prefix Average Matrix
-- statement:
--   Determinant of the prefix-average matrix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L63-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L63-L74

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

theorem NRR.AffineSubdivisionDeterminant.det_prefixAverageMatrix (n : Nat) :
    Matrix.det (prefixAverageMatrix n) =
      ∏ k : Fin (n + 1), (k.1 + 1 : Real)⁻¹ := by sorry
