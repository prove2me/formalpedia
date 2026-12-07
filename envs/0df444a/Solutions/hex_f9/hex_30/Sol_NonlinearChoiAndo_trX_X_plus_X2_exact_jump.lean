-- Prove2me | solution 1 for NonlinearChoiAndo.trX_X_plus_X2_exact_jump
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:20:02.056008+00:00
-- url     : https://prove2.me/submissions/d73cd420-4c7a-4706-85f4-281622426b4b

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (m : Int) :
    let V1 : Mat2 := ⟨1, 0, 0, m⟩
    let V2 : Mat2 := ⟨0, 1, m, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    A.tr * A.a + C.tr * C.a - 2 * (B.tr * B.a) = 2 * (m * m + 1) ∧
    (Mat2.sq A).a + (Mat2.sq C).a - 2 * (Mat2.sq B).a = 2 - 2 * (m * m) := by
  dsimp only [Mat2.mul, Mat2.trans, Mat2.tr, Mat2.sq]
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_one]
  constructor <;> omega
