-- Prove2me | Theorems.hex_22.hex_03.Thm_RungeKuttaOrderConditions_Butcher_heun_ord1
-- name    : RungeKuttaOrderConditions.Butcher.heun_ord1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-20T23:57:58.838339+00:00
-- url     : https://prove2.me/theorems/2203671e-ac05-4cb1-be80-9348a709f830
-- title:
--   Butcher: heun ord1
-- statement:
--   The Butcher construction uses the heun ord1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/RungeKuttaOrderConditions/ButcherOrder.lean#L316-L316
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/RungeKuttaOrderConditions/ButcherOrder.lean#L316-L316

module
public import Mathlib.Algebra.Ring.Rat
public meta import Mathlib.Tactic.Basic
public meta import Mathlib.Tactic.ToAdditive
public meta import Mathlib.Tactic.ToDual
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_58.hex_0b.Def_LeanPool_RungeKuttaOrderConditions_ButcherOrder
set_option autoImplicit true
@[expose] public section
public section
open RungeKuttaOrderConditions RungeKuttaOrderConditions.Butcher
variable {K : Type*} [CommRing K]

theorem RungeKuttaOrderConditions.Butcher.heun_ord1 : orderCond heunA heunB t1 := by sorry
