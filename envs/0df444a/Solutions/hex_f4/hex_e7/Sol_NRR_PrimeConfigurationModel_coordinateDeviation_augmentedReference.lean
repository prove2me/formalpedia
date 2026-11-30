-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.coordinateDeviation_augmentedReference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:31:37.766286+00:00
-- url     : https://prove2.me/submissions/2f9aee26-b138-4e54-9f5b-ad1b72112b02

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
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp) (z : M.Point × SignedInterval) :
    coordinateDeviation hp.pos (M.augmentedReference z) = M.scaledReference z.1 := by
  change coordinateDeviation hp.pos
    (reconstructCoordinates p (M.scaledReference z.1, (z.2 : ℝ))) = _
  exact coordinateDeviation_reconstruct hp.pos _ _
end NRR.PrimeConfigurationModel
