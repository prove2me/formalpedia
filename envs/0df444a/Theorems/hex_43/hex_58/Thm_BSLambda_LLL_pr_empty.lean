-- Prove2me | Theorems.hex_43.hex_58.Thm_BSLambda_LLL_pr_empty
-- name    : BSLambda.LLL.pr_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T00:44:52.654499+00:00
-- url     : https://prove2.me/theorems/43589434-02ae-4c12-8e50-d903260842f7
-- title:
--   LLL: pr empty
-- statement:
--   The empty event has probability zero.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BlockSpectralSensitivity/LLL/Prob.lean#L64-L64
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BlockSpectralSensitivity/LLL/Prob.lean#L64-L64

module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_78.hex_cc.Def_LeanPool_BlockSpectralSensitivity_LLL_Prob
set_option autoImplicit true
@[expose] public section
public section
open BSLambda BSLambda.LLL
variable {A : Type*} [Fintype A] [DecidableEq A]
variable {β : A → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
omit [(a : A) → DecidableEq (β a)]

theorem BSLambda.LLL.pr_empty : pr (∅ : Finset (Cfg β)) = 0 := by sorry
