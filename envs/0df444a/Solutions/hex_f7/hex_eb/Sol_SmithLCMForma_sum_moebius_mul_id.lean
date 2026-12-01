-- Prove2me | solution 1 for SmithLCMForma.sum_moebius_mul_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:54.962322+00:00
-- url     : https://prove2.me/submissions/d37a3ac4-2fb7-4de7-951a-f5b335e953e1

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic
import Definitions.hex_e5.hex_a3.Def_SmithLCMForma
import Theorems.hex_29.hex_f3.Thm_SmithLCMForma_sum_moebius_mul_eq_prod_one_sub

set_option autoImplicit true
open ArithmeticFunction Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius
open SmithLCMForma
variable {R : Type*} [CommRing R]
namespace SmithLCMForma
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℚ) * (d : ℚ)
      = ∏ p ∈ n.primeFactors, (1 - (p : ℚ)) := by
  -- `id` como funcion aritmetica sobre Q es la coercion natCast de la de N.
  have := sum_moebius_mul_eq_prod_one_sub
    (R := ℚ) ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℚ)
    ArithmeticFunction.isMultiplicative_id.natCast hn
  simpa using this
end SmithLCMForma
