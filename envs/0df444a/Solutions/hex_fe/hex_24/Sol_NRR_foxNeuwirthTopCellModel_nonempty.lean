-- Prove2me | solution 1 for NRR.foxNeuwirthTopCellModel_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:39:26.347711+00:00
-- url     : https://prove2.me/submissions/54d73584-4264-4020-a08b-634a3f974131

import Mathlib
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_1c.hex_c5.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCells
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel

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
variable {p : ℕ}
namespace NRR
theorem _root_.solution
    (hp : Nat.Prime p) :
    Nonempty (PrimeConfigurationModel hp) := by
  exact ⟨foxNeuwirthTopCellModel hp⟩
end NRR
