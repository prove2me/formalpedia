-- Prove2me | solution 2 for NRR.PrimeConfigurationModel.scaledReference_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.340503+00:00
-- url     : https://prove2.me/submissions/040ebb85-0cd7-4d0d-9c88-b863bbb2170f

import Mathlib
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
theorem solution
    (M : PrimeConfigurationModel hp) (x : M.Point) (i : Fin p) :
    M.scaledReference x i = M.referenceScale x * M.reference x i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold M.scaledReference; try unfold M.referenceScale; try unfold M.reference; first | rfl | simp_all | ring | omega | grind | aesop)
