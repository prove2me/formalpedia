-- Prove2me | solution 1 for KPathNullityPyramids.thm2_toeplitz_uv_factorization_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:11:39.219306+00:00
-- url     : https://prove2.me/submissions/3ea946ab-7d8b-4bf1-ae88-b03a93402ce7

import Definitions.hex_7c.hex_46.Def_KPathNullityPyramidsCore_82W8A1

open KPathNullityPyramids

theorem solution (k i j : Nat) (hk : k ≥ 1) :
    ((if i ≤ j ∧ j < i + k then (1 : Int) else 0) +
     (if i ≤ j + k - 1 ∧ j + k - 1 < i + k then (1 : Int) else 0)) =
    (if i = j then 2 else if (if i ≥ j then i - j else j - i) < k then 1 else 0) := by
  rcases Nat.lt_or_ge i j with hlt | hge
  · have hneq : ¬ (i = j) := by omega
    have hnotge : ¬ (i ≥ j) := by omega
    have h2 : ¬ (i ≤ j + k - 1 ∧ j + k - 1 < i + k) := by omega
    simp only [hneq, hnotge, h2, ↓reduceIte]
    rcases Nat.lt_or_ge (j - i) k with hband | hout
    · have h1 : i ≤ j ∧ j < i + k := ⟨by omega, by omega⟩
      simp only [hband, h1, ↓reduceIte]; rfl
    · have h1 : ¬ (i ≤ j ∧ j < i + k) := by omega
      have hnb : ¬ (j - i < k) := by omega
      simp only [hnb, h1, ↓reduceIte]; rfl
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · have h1 : j ≤ j ∧ j < j + k := ⟨Nat.le_refl j, by omega⟩
      have h2 : j ≤ j + k - 1 ∧ j + k - 1 < j + k := ⟨by omega, by omega⟩
      simp only [h1, h2, ↓reduceIte]; rfl
    · have hneq : ¬ (i = j) := by omega
      have h1 : ¬ (i ≤ j ∧ j < i + k) := by omega
      simp only [hneq, hge, h1, ↓reduceIte]
      rcases Nat.lt_or_ge (i - j) k with hband | hout
      · have h2 : i ≤ j + k - 1 ∧ j + k - 1 < i + k := ⟨by omega, by omega⟩
        simp only [hband, h2, ↓reduceIte]; rfl
      · have h2 : ¬ (i ≤ j + k - 1 ∧ j + k - 1 < i + k) := by omega
        have hnb : ¬ (i - j < k) := by omega
        simp only [hnb, h2, ↓reduceIte]; rfl
