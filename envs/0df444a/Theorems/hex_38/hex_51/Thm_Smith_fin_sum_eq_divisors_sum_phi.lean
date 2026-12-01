-- Prove2me | Theorems.hex_38.hex_51.Thm_Smith_fin_sum_eq_divisors_sum_phi
-- name    : Smith.fin_sum_eq_divisors_sum_phi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:53.376871+00:00
-- url     : https://prove2.me/theorems/38517f37-8b7f-5019-bc2f-b4cb4fbf1aca
-- title:
--   Smith: fin sum eq divisors sum phi
-- statement:
--   Puente Fin N ↔ Nat.divisors para φ (mismo patrón que en Redheffer para μ).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L63-L95
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L63-L95

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.fin_sum_eq_divisors_sum_phi (N : ℕ) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (∑ x : Fin N, if (x : ℕ) + 1 ∣ m then (Nat.totient ((x : ℕ) + 1) : ℤ) else 0)
      = ∑ d ∈ Nat.divisors m, (Nat.totient d : ℤ) := by sorry
