-- Prove2me | solution 3 for HurwitzQ.mem_hurwitzIntegersQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:50.261543+00:00
-- url     : https://prove2.me/submissions/fb90bdfc-21d5-46b8-9bd2-b8895b39dea4

import Definitions.hex_80.hex_a1.Def_HurwitzQ_hurwitzIntegersQ
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring

open Quaternion QuaternionAlgebra HurwitzQ
theorem solution (q : ℍ[ℚ]) :
    q ∈ hurwitzIntegersQ ↔ allIntCoordsQ q ∨ allHalfIntCoordsQ q := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold allIntCoordsQ; try unfold allHalfIntCoordsQ; first | tauto | simp_all | grind | aesop)
