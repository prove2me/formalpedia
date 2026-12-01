-- Prove2me | Theorems.hex_29.hex_f3.Thm_SmithLCMForma_sum_moebius_mul_eq_prod_one_sub
-- name    : SmithLCMForma.sum_moebius_mul_eq_prod_one_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:30.076213+00:00
-- url     : https://prove2.me/theorems/29f3fd39-0483-53d2-99cc-c4ef2b779b2a
-- title:
--   Smith LCMForma: sum moebius mul eq prod one sub
-- statement:
--   **La identidad, ahora para TODO `n ≥ 1`.**
--
--       `Σ_{d|n} μ(d)·f(d) = Π_{p|n} (1 - f p)`
--
--       Se reduce al radical: los sumandos con `d` no libre de cuadrados valen cero,
--       y los que quedan son justo los divisores del radical.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCMForma.lean#L50-L68
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCMForma.lean#L50-L68

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic
import Definitions.hex_e5.hex_a3.Def_SmithLCMForma
set_option autoImplicit true
open ArithmeticFunction Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius
open SmithLCMForma
variable {R : Type*} [CommRing R]

theorem SmithLCMForma.sum_moebius_mul_eq_prod_one_sub (f : ArithmeticFunction R)
    (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : R) * f d = ∏ p ∈ n.primeFactors, (1 - f p) := by sorry
