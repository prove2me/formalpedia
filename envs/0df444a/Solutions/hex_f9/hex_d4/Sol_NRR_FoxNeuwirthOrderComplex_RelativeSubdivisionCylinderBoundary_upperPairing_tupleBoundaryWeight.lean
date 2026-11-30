-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.upperPairing_tupleBoundaryWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:22:25.299605+00:00
-- url     : https://prove2.me/submissions/4d633b6e-6114-4281-a23a-08210314c9a7

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
import Theorems.hex_f8.hex_51.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_upper_boundary_pairing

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
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
theorem _root_.solution
    (R : Type) [CommRing R] (d : Nat)
    (W : (Fin (d + 1) → Delta (d + 1) × Set.Icc (0 : Real) 1) → R) :
    RelativeSubdivisionCylinderCombinatorics.Oriented.upperPairing R (d + 1)
        (tupleBoundaryWeight (d + 1) W) =
      ∑ k : Fin (d + 2), SimplicialChain.faceSign k *
        RelativeSubdivisionCylinderCombinatorics.Oriented.upperPairing R d
          (fun v => W (sideTuple d k v)) := by
  unfold RelativeSubdivisionCylinderCombinatorics.Oriented.upperPairing
  unfold sideTuple
  exact upper_boundary_pairing R d W
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
