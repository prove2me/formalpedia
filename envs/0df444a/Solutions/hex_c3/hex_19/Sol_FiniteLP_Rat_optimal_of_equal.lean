-- Prove2me | solution 1 for FiniteLP.Rat.optimal_of_equal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:00:48.368762+00:00
-- url     : https://prove2.me/submissions/e49a8977-e29e-4767-9305-28825c6c14a2

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Set
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP
public import Theorems.hex_22.hex_a1.Thm_FiniteLP_Rat_weak_duality

set_option autoImplicit true
@[expose] public section
public section
open Finset
open FiniteLP FiniteLP.Rat
variable {I E : Type*} [Fintype I] [Fintype E]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : I → E → K} {g : I → K}
namespace FiniteLP.Rat
theorem _root_.solution (p : PrimalFeasible A) (d : DualFeasible A g)
    (heq : primalValue g p = dualValue d) :
    (∀ p' : PrimalFeasible A, primalValue g p' ≤ primalValue g p) ∧
    (∀ d' : DualFeasible A g, dualValue d ≤ dualValue d') := by
  constructor
  · intro p'; rw [heq]; exact weak_duality p' d
  · intro d'; rw [← heq]; exact weak_duality p d'
end FiniteLP.Rat
