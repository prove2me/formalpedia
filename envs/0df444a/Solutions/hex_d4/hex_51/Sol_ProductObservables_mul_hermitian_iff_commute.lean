-- Prove2me | solution 1 for ProductObservables.mul_hermitian_iff_commute
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:22:34.385543+00:00
-- url     : https://prove2.me/submissions/0aac2690-a23d-4ca6-a236-126232e225de

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs
namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem _root_.solution (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).IsHermitian ↔ A * B = B * A := by
  constructor
  · intro h
    have := h.eq
    rw [Matrix.conjTranspose_mul, hA.eq, hB.eq] at this
    exact this.symm
  · intro h
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, h]
end ProductObservables
