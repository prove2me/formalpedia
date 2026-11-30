-- Prove2me | Theorems.hex_44.hex_67.Thm_SYK_MajoranaSystem_psiProduct_star_mul_self
-- name    : SYK.MajoranaSystem.psiProduct_star_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:25.096615+00:00
-- url     : https://prove2.me/theorems/4467e18f-3e8c-5fa8-a29b-0c21517d6a76
-- title:
--   Majorana System: psi Product star mul self
-- statement:
--   The Majorana System construction uses the psi Product star mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L248-L251
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L248-L251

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

theorem SYK.MajoranaSystem.psiProduct_star_mul_self (s : InteractionIndex N q) :
    star (M.psiProduct s) * M.psiProduct s = 1 := by sorry
