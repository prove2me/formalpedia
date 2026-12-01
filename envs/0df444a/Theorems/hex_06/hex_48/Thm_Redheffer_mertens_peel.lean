-- Prove2me | Theorems.hex_06.hex_48.Thm_Redheffer_mertens_peel
-- name    : Redheffer.mertens_peel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:45.888843+00:00
-- url     : https://prove2.me/theorems/0648807e-27d3-5f0c-acdc-b1010d5b6225
-- title:
--   Redheffer: mertens peel
-- statement:
--   The Redheffer construction uses the mertens peel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L227-L232
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L227-L232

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

theorem Redheffer.mertens_peel (N : ℕ) : mertens (N + 1) = 1 + ∑ k ∈ Finset.Icc 2 (N + 1), (μ k : ℤ) := by sorry
