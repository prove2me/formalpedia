-- Prove2me | Theorems.hex_1f.hex_91.Thm_Complex_addNat_mem_mvBetaConvergent
-- name    : Complex.addNat_mem_mvBetaConvergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:10:02.287491+00:00
-- url     : https://prove2.me/theorems/1f91ef79-d98d-589a-b774-06de5fc43667
-- title:
--   Complex: add Nat mem mv Beta Convergent
-- statement:
--   Adding nonnegative integers coordinatewise preserves `mvBetaConvergent`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L58-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L58-L62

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
omit [Fintype ι]

theorem Complex.addNat_mem_mvBetaConvergent {b : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (m : ι → ℕ) : (fun i ↦ b i + (m i : ℂ)) ∈ mvBetaConvergent := by sorry
