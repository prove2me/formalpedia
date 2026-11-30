-- Prove2me | solution 1 for Erdos274.ExpWeight.tsum_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:17.802428+00:00
-- url     : https://prove2.me/submissions/19f2bb9e-a2ae-4187-923b-ccd19a71b37b

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_2d.hex_2a.Thm_Erdos274_ExpWeight_tsum_pi_fin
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
namespace Erdos274.ExpWeight
theorem _root_.solution (f : ι → ℕ → ℝ≥0∞) : ∑' z : ι → ℕ, ∏ i, f i (z i) = ∏ i, ∑' m, f i m := by
  let e := Fintype.equivFin ι
  rw [← (e.arrowCongr (Equiv.refl ℕ)).symm.tsum_eq]
  have h1 : ∀ y : Fin (Fintype.card ι) → ℕ,
      ∏ i, f i ((e.arrowCongr (Equiv.refl ℕ)).symm y i) = ∏ k, f (e.symm k) (y k) := fun y ↦
    Fintype.prod_equiv e _ _ fun i ↦ by simp [Equiv.arrowCongr]
  simp only [h1]
  rw [tsum_pi_fin]
  exact (Fintype.prod_equiv e _ _ fun i ↦ by simp).symm
end Erdos274.ExpWeight
