-- Prove2me | solution 2 for NRR.FoxNeuwirth.uniformWeights_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.038387+00:00
-- url     : https://prove2.me/submissions/06daccbc-f36a-40f4-bfd4-c6159b31f125

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth
theorem solution
    (hp : Nat.Prime p) (i : Fin p) :
    uniformWeights hp i = 1 / (p : Real) := by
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
