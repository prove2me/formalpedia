-- Prove2me | solution 1 for SmithLCM.smithR_determinant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:21.994494+00:00
-- url     : https://prove2.me/submissions/0c1dce11-001d-4e50-b801-8e9f2b6f7321

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
import Theorems.hex_11.hex_9d.Thm_SmithLCM_det_zetaR
import Theorems.hex_b2.hex_5c.Thm_SmithLCM_smithR_eq_factorizacion
import Theorems.hex_ba.hex_b9.Thm_SmithLCM_det_diagR

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) (f g : ℕ → R)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) :
    (smithR N f).det = ∏ i : Fin N, g ((i : ℕ) + 1) := by
  rw [smithR_eq_factorizacion N f g hyp, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, det_zetaR, det_diagR]
  ring
end SmithLCM
