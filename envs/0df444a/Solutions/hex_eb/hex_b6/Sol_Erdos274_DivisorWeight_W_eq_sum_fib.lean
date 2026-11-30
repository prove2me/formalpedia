-- Prove2me | solution 1 for Erdos274.DivisorWeight.W_eq_sum_fib
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:00.044799+00:00
-- url     : https://prove2.me/submissions/04b0c833-7869-4706-8c82-9d8d168043fc

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_cd.hex_a0.Thm_Erdos274_DivisorWeight_mem_fib_prod
public import Theorems.hex_a1.hex_19.Thm_Erdos274_DivisorWeight_eq_of_mem_fib
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi
namespace Erdos274.DivisorWeight
theorem _root_.solution {n : ℕ} (hn : Smooth q n) (r : ι → ℝ≥0∞) (S : Set (ι → ℕ)) :
    W r S = ∑ e ∈ n.divisors, W r (S ∩ fib (vec q n) (vec q e)) := by
  simp only [W]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  refine tsum_congr fun z ↦ ?_
  obtain ⟨he₀, hz⟩ := mem_fib_prod hq hqi hn z
  rw [Finset.sum_eq_single _ (fun e he hne ↦ indicator_of_notMem
    (fun h ↦ hne (eq_of_mem_fib hq hqi hn he he₀ h.2 hz)) _) (fun h ↦ absurd he₀ h)]
  by_cases hS : z ∈ S
  · rw [indicator_of_mem hS, indicator_of_mem (mem_inter hS hz)]
  · rw [indicator_of_notMem hS, indicator_of_notMem fun h ↦ hS h.1]
end Erdos274.DivisorWeight
