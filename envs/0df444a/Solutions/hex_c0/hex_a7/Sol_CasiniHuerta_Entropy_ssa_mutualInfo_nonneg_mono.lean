-- Prove2me | solution 1 for CasiniHuerta.Entropy.ssa_mutualInfo_nonneg_mono
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:10.687624+00:00
-- url     : https://prove2.me/submissions/e78bd0de-9e46-47c4-949e-59e59b9b9d91

import Mathlib
import Definitions.hex_3c.hex_c6.Def_CasiniHuerta_Entropy_mutualInfo

open CasiniHuerta.Entropy

theorem solution {X : Type*} (S : Set X → ℝ) (hssa : CasiniHuerta.Entropy.StrongSubadditive S)
    (hempty : S ∅ = 0) :
    (∀ A B : Set X, Disjoint A B → 0 ≤ CasiniHuerta.Entropy.mutualInfo S A B) ∧
    (∀ A B C : Set X, B ⊆ C → Disjoint A C →
      CasiniHuerta.Entropy.mutualInfo S A B ≤ CasiniHuerta.Entropy.mutualInfo S A C) := by
  refine ⟨fun A B hAB => ?_, fun A B C hBC hAC => ?_⟩
  · have h := hssa A B
    rw [Set.disjoint_iff_inter_eq_empty.mp hAB, hempty] at h
    unfold CasiniHuerta.Entropy.mutualInfo
    linarith
  · have h := hssa (A ∪ B) C
    have hu : A ∪ B ∪ C = A ∪ C := by
      rw [Set.union_assoc, Set.union_eq_right.mpr hBC]
    have hi : (A ∪ B) ∩ C = B := by
      rw [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp hAC,
        Set.empty_union, Set.inter_eq_left.mpr hBC]
    rw [hu, hi] at h
    unfold CasiniHuerta.Entropy.mutualInfo
    linarith
