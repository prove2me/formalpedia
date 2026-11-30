-- Prove2me | solution 1 for NUS.unitRelation_normalize_at_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:29:46.080527+00:00
-- url     : https://prove2.me/submissions/6fbfd6bb-cbff-42c6-8ebe-91d0bd5a8b49

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [DecidableEq V]
    {w : V → ℤ} (i : V) (hu : IsUnitRelation w) (hi : w i = 1) :
    w = Pi.single i 1 ∨
      ∃ b, b ≠ i ∧ w = Pi.single i 1 - Pi.single b 1 := by
  rcases hu with ⟨a, ha⟩ | ⟨a, b, hab, ha⟩ | ⟨a, ha⟩ | ⟨a, b, hab, ha⟩
  · have hai : a = i := by
      by_contra h
      have hv := congrFun ha i
      simp [h] at hv hi
      omega
    subst a
    exact Or.inl ha
  · have hai : a = i := by
      by_contra hia
      have hbi : b ≠ i := by
        intro hbi
        subst b
        have hv := congrFun ha i
        simp [hia] at hv hi
        omega
      have hv := congrFun ha i
      simp [hia, hbi] at hv hi
      omega
    subst a
    exact Or.inr ⟨b, hab.symm, ha⟩
  · exfalso
    have hv := congrFun ha i
    by_cases hai : a = i <;> simp [hai] at hv hi <;> omega
  · have hbi : b = i := by
      by_contra hbi
      have hai : a ≠ i := by
        intro hai
        subst a
        have hv := congrFun ha i
        simp [hbi] at hv hi
        omega
      have hv := congrFun ha i
      simp [hai, hbi] at hv hi
      omega
    subst b
    right
    refine ⟨a, hab, ?_⟩
    rw [ha]
    ext v
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
end NUS
