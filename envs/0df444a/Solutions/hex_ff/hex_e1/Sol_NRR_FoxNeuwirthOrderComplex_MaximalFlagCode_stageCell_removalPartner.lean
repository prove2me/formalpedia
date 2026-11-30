-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageCell_removalPartner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:19.092055+00:00
-- url     : https://prove2.me/submissions/aa5fc44f-68d1-4558-8166-d6cbdaed2adc

import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Theorems.hex_80.hex_3d.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_stageCell_ext
import Theorems.hex_65.hex_06.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_retainedBars_removalPartner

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
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution
    (hp : Nat.Prime p) (i : Fin (p - 2)) (z : Code p) (j : Fin p)
    (hj : j.1 ≠ i.1 + 1) :
    stageCell (removalPartner hp i z) j = stageCell z j := by
  have hbars := retainedBars_removalPartner hp i z j hj
  apply stageCell_ext hbars
  · intro x
    unfold stageBlock
    rw [hbars]
    rfl
  · rfl
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
