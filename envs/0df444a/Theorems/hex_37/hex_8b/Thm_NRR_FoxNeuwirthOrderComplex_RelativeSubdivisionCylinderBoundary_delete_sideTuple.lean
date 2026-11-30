-- Prove2me | Theorems.hex_37.hex_8b.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_delete_sideTuple
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.delete_sideTuple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:47.860583+00:00
-- url     : https://prove2.me/theorems/378b1aac-1582-544d-bc97-95ef8e1f82be
-- title:
--   Relative Subdivision Cylinder Boundary: delete side Tuple
-- statement:
--   Deleting a vertex from an embedded side tuple commutes with the side embedding.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L211-L219
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L211-L219

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.delete_sideTuple
    (d : Nat) (k : Fin (d + 2))
    (v : Fin (d + 2) → Delta d × Set.Icc (0 : Real) 1)
    (j : Fin (d + 2)) :
    sideTuple d k (deleteTuple v j) =
      fun i : Fin (d + 1) =>
        RelativeSubdivisionCylinderCombinatorics.sidePoint d k
          (v (j.succAbove i)) := by sorry
