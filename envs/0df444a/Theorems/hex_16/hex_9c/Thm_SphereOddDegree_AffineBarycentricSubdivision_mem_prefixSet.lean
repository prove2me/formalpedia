-- Prove2me | Theorems.hex_16.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_mem_prefixSet
-- name    : SphereOddDegree.AffineBarycentricSubdivision.mem_prefixSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:31.018991+00:00
-- url     : https://prove2.me/theorems/169ca9ee-1d25-5dc5-95ef-f73f98652837
-- title:
--   Affine Barycentric Subdivision: mem prefix Set
-- statement:
--   The Affine Barycentric Subdivision construction uses the mem prefix Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L184-L200
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L184-L200

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.mem_prefixSet
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (r j : Fin (n + 1)) :
    j ∈ prefixSet n pi r ↔ pi.symm j <= r := by sorry
