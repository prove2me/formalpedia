-- Prove2me | Theorems.hex_08.hex_5c.Thm_SmithLCM_fin_sum_eq_divisors_sum
-- name    : SmithLCM.fin_sum_eq_divisors_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:14.197346+00:00
-- url     : https://prove2.me/theorems/085c7bb4-fabe-5715-8cf8-d7e724c3ee6a
-- title:
--   Smith LCM: fin sum eq divisors sum
-- statement:
--   El puente `Fin N ↔ Nat.divisors m`, ahora genérico en el sumando.
--       Es puro manejo de índices: no mira lo que hay dentro de `g`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L90-L120
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L90-L120

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.fin_sum_eq_divisors_sum (N m : ℕ) (g : ℕ → R) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (∑ x : Fin N, if (x : ℕ) + 1 ∣ m then g ((x : ℕ) + 1) else 0)
      = ∑ d ∈ Nat.divisors m, g d := by sorry
