-- Prove2me | Theorems.hex_3a.hex_6c.Thm_Complex_mvBeta_eq_one_of_unique
-- name    : Complex.mvBeta_eq_one_of_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:10:14.862577+00:00
-- url     : https://prove2.me/theorems/3a6c96ad-1747-410b-b00e-dc0deaf8bb5a
-- title:
--   Complex: mv Beta eq one of unique
-- statement:
--   On a singleton index type, `mvBeta` equals one throughout its convergence domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L83-L86
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L83-L86

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]

theorem Complex.mvBeta_eq_one_of_unique [Unique ι] {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    mvBeta b = 1 := by sorry
