-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.orderComplexModel_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:38:45.732131+00:00
-- url     : https://prove2.me/submissions/11b739cc-2f68-4f96-b85b-322bd9f4a988

import Mathlib
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization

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
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
namespace NRR.FoxNeuwirthOrderComplex
theorem _root_.solution (hp : Nat.Prime p) :
    Nonempty (PrimeConfigurationModel hp) :=
  ⟨orderComplexModel hp⟩
end NRR.FoxNeuwirthOrderComplex
