-- Prove2me | solution 1 for Erdos274.mass_union_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:08.361384+00:00
-- url     : https://prove2.me/submissions/5a25d1e2-8730-4cc2-a3a9-ae19f28bea9c

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.mass_empty
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_singleton

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  classical
  have hdis : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ T = S ∪ (T \ S) := by ext x; simp
  rw [mass, hunion, Finset.sum_union hdis, mass, mass]
  exact Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset (show T \ S ⊆ T from Finset.sdiff_subset)) _
end Erdos274
