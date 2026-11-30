-- Prove2me | Theorems.hex_43.hex_43.Thm_SYK_hamiltonian_self_adjoint
-- name    : SYK.hamiltonian_self_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:33.373199+00:00
-- url     : https://prove2.me/theorems/4343f80f-5152-59aa-91ae-0145c9746f3d
-- title:
--   SYK: hamiltonian self adjoint
-- statement:
--   The even-`q` phase makes the deterministic SYK Hamiltonian self-adjoint.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L312-L322
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L312-L322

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

theorem SYK.hamiltonian_self_adjoint
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (P : Params) (M : MajoranaSystem P.N A)
    (J : InteractionIndex P.N P.q → ℝ) :
    star (hamiltonian P M J) = hamiltonian P M J := by sorry
