-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.coordinateMean_augmentedReference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:31:21.873724+00:00
-- url     : https://prove2.me/submissions/029149f8-83b5-472c-8954-0a9683ecfe0c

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
    coordinateMean hp.pos (M.augmentedReference z) = (z.2 : ℝ) := by
  change coordinateMean hp.pos
    (reconstructCoordinates p (M.scaledReference z.1, (z.2 : ℝ))) = _
  exact coordinateMean_reconstruct hp.pos _ _
end NRR.PrimeConfigurationModel
