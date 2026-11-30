-- Prove2me | Theorems.hex_27.hex_a8.Thm_Complex_mvBeta_addNat
-- name    : Complex.mvBeta_addNat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:11:03.745488+00:00
-- url     : https://prove2.me/theorems/27a806a0-8889-4f67-a797-8dc553ffbf35
-- title:
--   Complex: mv Beta add Nat
-- statement:
--   Positive integer translates of `mvBeta` on its absolutely convergent domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L134-L149
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L134-L149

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

theorem Complex.mvBeta_addNat {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (m : ι → ℕ) :
    mvBeta (fun i : ι => b i + (m i : ℂ)) * (ascPochhammer ℂ (∑ i, m i)).eval (∑ i, b i) =
    mvBeta b * ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by sorry
