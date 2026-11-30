-- Prove2me | Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
-- name    : DirichletTransform.TwoVariable.pair_comp_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:20.800834+00:00
-- url     : https://prove2.me/theorems/17b33a9a-5bfe-5765-ae7d-24c3b6c7789a
-- title:
--   Two Variable: pair comp swap
-- statement:
--   Composing a pair with the two-coordinate transposition exchanges its entries.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Basic.lean#L33-L35
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Basic.lean#L33-L35

module
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Matrix
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.pair_comp_swap (x y : ℂ) : pair x y ∘ swap = pair y x := by sorry
