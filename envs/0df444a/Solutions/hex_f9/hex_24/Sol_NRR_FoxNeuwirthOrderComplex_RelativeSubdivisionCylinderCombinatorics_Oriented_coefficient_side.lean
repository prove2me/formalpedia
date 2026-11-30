-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented.coefficient_side
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:49.029964+00:00
-- url     : https://prove2.me/submissions/a800d37a-bb44-4b5c-a0bb-af6dca0d0294

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented
open SphereOddDegree.AffineBarycentricSubdivision
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented
theorem _root_.solution
    (R : Type) [CommRing R]
    (d : Nat) (k : Fin (d + 2)) (q : Cell d) :
    coefficient R (d + 1) (sideCell d k q) =
      -((-1 : R) ^ k.1) * coefficient R d q := rfl
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented
