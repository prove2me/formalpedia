-- Prove2me | Theorems.hex_36.hex_d4.Thm_SYK_MajoranaSystem_interactionOperator_mul_generator_of_mem
-- name    : SYK.MajoranaSystem.interactionOperator_mul_generator_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:26.462144+00:00
-- url     : https://prove2.me/theorems/36d4913f-e7a3-5a82-b148-46ff732dec00
-- title:
--   Majorana System: interaction Operator mul generator of mem
-- statement:
--   For even degree, the interaction anticommutes with each included generator.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L290-L300
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L290-L300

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

theorem SYK.MajoranaSystem.interactionOperator_mul_generator_of_mem
    (hq : Even q) (s : InteractionIndex N q) (i : Fin N) (hi : i ∈ s.1) :
    M.interactionOperator s * M.ψ i = -(M.ψ i * M.interactionOperator s) := by sorry
