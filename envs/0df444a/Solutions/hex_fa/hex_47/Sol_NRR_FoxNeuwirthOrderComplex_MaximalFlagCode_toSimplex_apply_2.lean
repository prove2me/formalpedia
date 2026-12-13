-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:23.996924+00:00
-- url     : https://prove2.me/submissions/eb350461-766b-469b-9586-15651694edd5

import Mathlib
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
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
theorem solution
    (hp : Nat.Prime p) (z : Code p) (i : Fin (p - 1 + 1)) :
    toSimplex hp z i = stageCell z (stageIndex hp i) := by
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
  | (try unfold toSimplex; try unfold stageCell; try unfold stageIndex; first | rfl | simp_all | ring | omega | grind | aesop)
