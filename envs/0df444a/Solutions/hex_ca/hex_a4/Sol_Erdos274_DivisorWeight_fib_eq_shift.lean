-- Prove2me | solution 1 for Erdos274.DivisorWeight.fib_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:09.534439+00:00
-- url     : https://prove2.me/submissions/05d54e72-9869-4c2f-ad24-151fe49fca20

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_0d.hex_13.Thm_Erdos274_ExpWeight_mem_shift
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
theorem _root_.solution {v b : ι → ℕ} (hb : b ≤ v) :
    fib v b = shift b (univ.pi fun i ↦ if b i < v i then {0} else univ) := by
  ext z
  simp only [fib, mem_shift, mem_univ_pi]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have : min (z i) (v i) = b i := h i
      change b i ≤ z i
      omega
    · have h1 : min (z i) (v i) = b i := h i
      have h2 : b i ≤ v i := hb i
      split_ifs with hi
      · simp only [Pi.sub_apply, mem_singleton_iff]
        omega
      · exact mem_univ _
  · rintro ⟨h1, h2⟩ i
    have h3 : b i ≤ z i := h1 i
    have h4 : b i ≤ v i := hb i
    have h5 := h2 i
    split_ifs at h5 with hi
    · simp only [Pi.sub_apply, mem_singleton_iff] at h5
      omega
    · omega
end Erdos274.DivisorWeight
