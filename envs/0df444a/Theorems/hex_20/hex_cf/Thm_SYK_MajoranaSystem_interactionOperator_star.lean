-- Prove2me | Theorems.hex_20.hex_cf.Thm_SYK_MajoranaSystem_interactionOperator_star
-- name    : SYK.MajoranaSystem.interactionOperator_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:58.555222+00:00
-- url     : https://prove2.me/theorems/20cfde41-9ae6-55eb-b61a-8717adcf33a0
-- title:
--   Majorana System: interaction Operator star
-- statement:
--   The Majorana System construction uses the interaction Operator star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L191-L195
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L191-L195

module
public import Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexConjugate
open SYK
open SYK.MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)

theorem SYK.MajoranaSystem.interactionOperator_star
    (hq : Even q) (s : InteractionIndex N q) :
    star (M.interactionOperator s) = M.interactionOperator s := by sorry
