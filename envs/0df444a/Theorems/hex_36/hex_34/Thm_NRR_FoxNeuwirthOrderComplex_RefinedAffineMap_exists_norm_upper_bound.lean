-- Prove2me | Theorems.hex_36.hex_34.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_exists_norm_upper_bound
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_norm_upper_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:48.094172+00:00
-- url     : https://prove2.me/theorems/3634d3e5-5697-5aee-995a-cf2a153263bf
-- title:
--   Refined Affine Map: exists norm upper bound
-- statement:
--   A uniform strict upper bound for a continuous map on the compact realization.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean#L55-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean#L55-L64

import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_norm_upper_bound
    (F : ContinuousCoordinateMap p) :
    ∃ B : Real, 0 < B ∧ ∀ x : Realization p, ‖F x‖ < B := by sorry
