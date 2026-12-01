-- Prove2me | Theorems.hex_43.hex_00.Thm_Smith_det_diagPhi
-- name    : Smith.det_diagPhi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:56.352177+00:00
-- url     : https://prove2.me/theorems/430050e7-7b31-50f0-99f0-0d51798cfd49
-- title:
--   Smith: det diag Phi
-- statement:
--   The Smith construction uses the det diag Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L125-L127
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L125-L127

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.det_diagPhi (N : ℕ) :
    (diagPhi N).det = ∏ i : Fin N, (Nat.totient ((i : ℕ) + 1) : ℤ) := by sorry
