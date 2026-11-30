-- Prove2me | solution 1 for NRR.FoxNeuwirth.actualTopBoundaryCoefficient_eq_zero_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:38:55.290752+00:00
-- url     : https://prove2.me/submissions/5d761f56-a2f6-4fff-bbde-5afe3d19a401

import Definitions.hex_7a.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_ActualCellularBoundary
import Mathlib.Data.Fintype.Sort
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (a : BarredPermutation p) :
    actualTopBoundaryCoefficient a = 0 :=
  actualTopBoundaryCoefficient_eq_zero hp (facetShuffleCardinality hp) a
end NRR.FoxNeuwirth
