-- Prove2me | solution 1 for NonlinearChoiAndo.mat2_cayley_hamilton
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:19:36.569938+00:00
-- url     : https://prove2.me/submissions/70b4a277-c2f2-4769-a353-12eab57c0fe6

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (X : Mat2) :
    (Mat2.sq X).a = X.tr * X.a - X.det ∧
    (Mat2.sq X).b = X.tr * X.b ∧
    (Mat2.sq X).c = X.tr * X.c ∧
    (Mat2.sq X).d = X.tr * X.d - X.det := by
  dsimp only [Mat2.sq, Mat2.mul, Mat2.tr, Mat2.det]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.add_mul, Int.mul_comm X.d X.a]; omega
  · rw [Int.add_mul, Int.mul_comm X.d X.b]
  · rw [Int.add_mul, Int.mul_comm X.a X.c]
  · rw [Int.add_mul, Int.mul_comm X.c X.b]; omega
