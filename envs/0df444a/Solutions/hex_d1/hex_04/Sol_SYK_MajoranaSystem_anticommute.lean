-- Prove2me | solution 1 for SYK.MajoranaSystem.anticommute
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:19.891181+00:00
-- url     : https://prove2.me/submissions/3b9af535-e002-486f-83b5-b813731db76c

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
namespace SYK.MajoranaSystem
theorem _root_.solution {i j : Fin N} (hij : i ≠ j) :
    M.ψ i * M.ψ j = -(M.ψ j * M.ψ i) := by
  have h := M.majorana_rel i j
  rw [if_neg hij] at h
  exact eq_neg_of_add_eq_zero_left h
end SYK.MajoranaSystem
