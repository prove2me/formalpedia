-- Prove2me | solution 1 for SmithLCM.det_diagId
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:27.234202+00:00
-- url     : https://prove2.me/submissions/2635afe3-eabc-45d1-958d-37213e91b503

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) :
    (diagId N).det = ∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ) := by
  simp [diagId, Matrix.det_diagonal]
end SmithLCM
