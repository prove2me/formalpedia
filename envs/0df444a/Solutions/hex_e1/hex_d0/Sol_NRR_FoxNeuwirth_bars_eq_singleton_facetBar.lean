-- Prove2me | solution 1 for NRR.FoxNeuwirth.bars_eq_singleton_facetBar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:36:16.421764+00:00
-- url     : https://prove2.me/submissions/73081982-cc3c-4455-aebf-3218e2d1ad84

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Definitions.hex_7a.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_ActualCellularBoundary

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2) :
    a.bars = {facetBar hp a ha} :=
  Classical.choose_spec
    (Finset.card_eq_one.mp (bars_card_eq_one_of_codimOne hp a ha))
end NRR.FoxNeuwirth
