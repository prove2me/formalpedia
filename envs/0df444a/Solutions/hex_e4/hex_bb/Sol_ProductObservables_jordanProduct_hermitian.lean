-- Prove2me | solution 1 for ProductObservables.jordanProduct_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:24:22.26966+00:00
-- url     : https://prove2.me/submissions/6e440f57-564d-4d2d-b704-8ab114e8a524

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs
namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem _root_.solution (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (jordanProduct A B).IsHermitian := by
  unfold jordanProduct Matrix.IsHermitian
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA.eq, hB.eq, add_comm]
end ProductObservables
