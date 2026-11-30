-- Prove2me | Theorems.hex_24.hex_69.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_norm_value_sub_original_le_of_oscillation
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.norm_value_sub_original_le_of_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:28.690883+00:00
-- url     : https://prove2.me/theorems/24696eec-9bb7-5caf-9c62-a7eccbe1271f
-- title:
--   Refined Affine Map: norm value sub original le of oscillation
-- statement:
--   Affine interpolation of samples differs from the original map by at most the oscillation on
--   the refined simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean#L131-L177
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean#L131-L177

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.norm_value_sub_original_le_of_oscillation
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N)
    (eps : Real)
    (hosc : ∀ u v : StandardSimplex (p - 1),
      dist (F (chart hp N q (StandardSimplex.toDelta u)))
        (F (chart hp N q (StandardSimplex.toDelta v))) < eps)
    (w : StandardSimplex (p - 1)) :
    ‖value hp N F q w - F (chart hp N q (StandardSimplex.toDelta w))‖ ≤ eps := by sorry
