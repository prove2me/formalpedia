-- Prove2me | Theorems.hex_02.hex_bf.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_exists_common_refinement_oscillation
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_common_refinement_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:28.908212+00:00
-- url     : https://prove2.me/theorems/02bf9009-619d-58e5-8403-9c77849e35e0
-- title:
--   Refined Affine Map: exists common refinement oscillation
-- statement:
--   Uniform oscillation bound on every refined top simplex at one sufficiently deep common
--   subdivision level.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean#L68-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean#L68-L127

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_common_refinement_oscillation
    (hp : Nat.Prime p)
    (F : ContinuousCoordinateMap p)
    {eps : Real} (heps : 0 < eps) :
    ∃ N : Nat, ∀ (q : TopCell hp N)
      (u v : StandardSimplex (p - 1)),
      dist (F (chart hp N q (StandardSimplex.toDelta u)))
        (F (chart hp N q (StandardSimplex.toDelta v))) < eps := by sorry
