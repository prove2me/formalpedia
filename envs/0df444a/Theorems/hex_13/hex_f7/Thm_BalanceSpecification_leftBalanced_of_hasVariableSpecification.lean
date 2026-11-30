-- Prove2me | Theorems.hex_13.hex_f7.Thm_BalanceSpecification_leftBalanced_of_hasVariableSpecification
-- name    : BalanceSpecification.leftBalanced_of_hasVariableSpecification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:53:58.125542+00:00
-- url     : https://prove2.me/theorems/13f702b3-cb67-46e0-a352-7a667ac813b4
-- title:
--   Balance Specification: left Balanced of has Variable Specification
-- statement:
--   Variable specification gives left-balancedness as well.
--
--   Source: https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/Specification.lean#L127-L135
-- source:
--   https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/Specification.lean#L127-L135

module
public import Definitions.hex_19.hex_58.Def_BalanceSpecificaton_CountBounds
public import Definitions.hex_2c.hex_74.Def_BalanceSpecificaton_LanguageProperties
public import Mathlib.Tactic
public import Definitions.hex_3a.hex_24.Def_BalanceSpecificaton_Specification
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
variable {A : Type*} [Fintype A] {L : Set (Word A)}

theorem BalanceSpecification.leftBalanced_of_hasVariableSpecification [TopologicalSpace A]
    {X : ShiftSpace A} (hX : X.carrier.Nonempty)
    (h : HasVariableSpecification X) : LeftBalanced (language X) := by sorry
