-- Prove2me | solution 1 for SYK.MajoranaSystem.majorana_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:20.448135+00:00
-- url     : https://prove2.me/submissions/1699e1e2-53e6-485f-86cf-6e1205462658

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
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
attribute [local simp] SYK.length_orderedIndices



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexConjugate
open SYK
open SYK.MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
namespace SYK.MajoranaSystem
theorem _root_.solution (i : Fin N) : M.ψ i * M.ψ i = 1 := by
  have h := M.majorana_rel i i
  rw [if_pos rfl] at h
  rw [← one_add_one_eq_two] at h
  apply smul_right_injective A (show (2 : ℂ) ≠ 0 by norm_num)
  simpa [two_smul] using h
end SYK.MajoranaSystem
