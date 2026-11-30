-- Prove2me | solution 1 for NRR.AAK.simplestRoute_terminalCancellation_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:53:59.053691+00:00
-- url     : https://prove2.me/submissions/6f233a59-4992-4292-a0f5-f57175e55dbf

import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Theorems.hex_bc.hex_d6.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_terminalMultiplicityTheorem

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.AAK
namespace NRR.AAK
theorem _root_.solution :
    FoxNeuwirthOrderComplex.TopFlagSubdivision.TerminalMultiplicityTheorem :=
  FoxNeuwirthOrderComplex.TopFlagSubdivision.terminalMultiplicityTheorem
end NRR.AAK
