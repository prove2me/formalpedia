-- Prove2me | Theorems.hex_07.hex_17.Thm_Complex_mvBeta_perm
-- name    : Complex.mvBeta_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:10:12.697646+00:00
-- url     : https://prove2.me/theorems/07173655-4366-5d3f-bc04-ad24a9da0274
-- title:
--   Complex: mv Beta perm
-- statement:
--   `mvBeta` is symmetric in its arguments.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L72-L80
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L72-L80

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

theorem Complex.mvBeta_perm (b : ι → ℂ) (σ : Equiv.Perm ι) :
    mvBeta (b ∘ σ) = mvBeta b := by sorry
