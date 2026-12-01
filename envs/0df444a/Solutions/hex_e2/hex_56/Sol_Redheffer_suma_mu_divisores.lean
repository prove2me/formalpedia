-- Prove2me | solution 1 for Redheffer.suma_mu_divisores
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:04.745997+00:00
-- url     : https://prove2.me/submissions/2e1d002a-ee69-4b79-9890-07179401e6de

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
theorem _root_.solution (k : ℕ) :
    (∑ d ∈ Nat.divisors k, (μ d : ℤ)) = if k = 1 then 1 else 0 := by
  have h : ((μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k
      = ∑ i ∈ Nat.divisors k, (μ i : ℤ) := ArithmeticFunction.coe_mul_zeta_apply
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
  rw [← h]; simp [ArithmeticFunction.one_apply]
end Redheffer
