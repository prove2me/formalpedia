-- Prove2me | solution 1 for Erdos274.DivisorWeight.primeFactors_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:14.758747+00:00
-- url     : https://prove2.me/submissions/7250886d-273d-4c42-988b-a43c562f5837

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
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
namespace Erdos274.DivisorWeight
theorem _root_.solution [Fintype ι] {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) :
    (n / e).primeFactors = (Finset.univ.filter fun i ↦ vec q e i < vec q n i).image q := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_div he,
    Finsupp.tsub_apply, Finset.mem_image]
  constructor
  · intro h
    have hp : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    obtain ⟨i, rfl⟩ := hn.2 p hp
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [vec]; omega⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have := (Finset.mem_filter.mp hi).2
    simp only [vec] at this
    omega
end Erdos274.DivisorWeight
