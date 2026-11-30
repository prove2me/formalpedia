-- Prove2me | Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
-- name    : DirichletTransform.TwoVariable.pair_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:19.954856+00:00
-- url     : https://prove2.me/theorems/2c7b032b-3227-4061-b1dd-e28184989739
-- title:
--   Two Variable: pair one
-- statement:
--   The first entry of a pair is its second argument.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Basic.lean#L23-L23
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Basic.lean#L23-L23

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

theorem DirichletTransform.TwoVariable.pair_one (x y : ℂ) : pair x y 1 = y := by sorry

attribute [defeq] DirichletTransform.TwoVariable.pair_one
