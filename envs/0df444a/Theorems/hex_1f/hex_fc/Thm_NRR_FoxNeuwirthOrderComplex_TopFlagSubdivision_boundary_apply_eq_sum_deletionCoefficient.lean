-- Prove2me | Theorems.hex_1f.hex_fc.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_boundary_apply_eq_sum_deletionCoefficient
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.boundary_apply_eq_sum_deletionCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:42:26.56491+00:00
-- url     : https://prove2.me/theorems/1ffc1969-69f0-5360-a094-8df1bb99c2a1
-- title:
--   Top Flag Subdivision: boundary apply eq sum deletion Coefficient
-- statement:
--   Boundary coefficients split as the sum over deleted positions.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L98-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L98-L103

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.boundary_apply_eq_sum_deletionCoefficient
    (hp : Nat.Prime p) (target : Simplex p (p - 2)) :
    boundary hp target =
      ∑ k : Fin ((p - 2) + 2), deletionCoefficient hp target k := by sorry
