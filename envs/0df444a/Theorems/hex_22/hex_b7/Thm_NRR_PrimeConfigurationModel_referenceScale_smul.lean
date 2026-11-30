-- Prove2me | Theorems.hex_22.hex_b7.Thm_NRR_PrimeConfigurationModel_referenceScale_smul
-- name    : NRR.PrimeConfigurationModel.referenceScale_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:33.184824+00:00
-- url     : https://prove2.me/theorems/22b7795b-9cad-51de-93c1-e3cd2f8f489e
-- title:
--   Prime Configuration Model: reference Scale smul
-- statement:
--   The Prime Configuration Model construction uses the reference Scale smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L71-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L71-L75

import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Definitions.hex_f5.hex_a3.Def_NRR_PrimeModel_AugmentedReference
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.referenceScale_smul
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (x : M.Point) :
    M.referenceScale (g • x) = M.referenceScale x := by sorry
