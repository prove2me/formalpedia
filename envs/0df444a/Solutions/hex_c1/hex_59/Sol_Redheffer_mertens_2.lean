-- Prove2me | solution 1 for Redheffer.mertens_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:16.286229+00:00
-- url     : https://prove2.me/submissions/4bcbf1bf-9d4c-4279-9280-364546015b88

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution : mertens 2 = 0 := by
  unfold mertens
  rw [show Finset.Icc 1 2 = {1, 2} by decide]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
end Redheffer
