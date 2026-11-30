-- Prove2me | solution 1 for Erdos274.ExpWeight.sum_add_weight_le_W_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:52.273803+00:00
-- url     : https://prove2.me/submissions/1e0178fc-e727-4cee-a6e2-92d9994891b0

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9b.hex_16.Thm_Erdos274_ExpWeight_W_mono
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_8b.hex_ed.Thm_Erdos274_ExpWeight_W_finset
attribute [local simp] Erdos274.ExpWeight.W_empty

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution {κ : Type*}
    (J : Finset κ) (f : κ → ι → ℕ) (hinj : Set.InjOn f J)
    (x : ι → ℕ) (S : Set (ι → ℕ)) (hx : x ∈ S)
    (hxnot : ∀ j ∈ J, x ≠ f j) (hS : ∀ j ∈ J, f j ∈ S) :
    (∑ j ∈ J, w r (f j)) + w r x ≤ W r S := by
  classical
  let T := J.image f
  have hxT : x ∉ T := by
    intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    exact hxnot j hj heq.symm
  calc (∑ j ∈ J, w r (f j)) + w r x
      = W r ((insert x T : Finset (ι → ℕ)) : Set (ι → ℕ)) := by
          rw [W_finset, Finset.sum_insert hxT, Finset.sum_image hinj]
          simp [add_comm]
    _ ≤ W r S := W_mono fun z hz ↦ by
          rw [Finset.coe_insert] at hz
          rcases hz with rfl | hz
          · exact hx
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
            exact hS j hj
end Erdos274.ExpWeight
