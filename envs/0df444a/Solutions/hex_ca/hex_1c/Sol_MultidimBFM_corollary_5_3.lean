-- Prove2me | solution 1 for MultidimBFM.corollary_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:29:34.735483+00:00
-- url     : https://prove2.me/submissions/0f29e316-297a-454e-9745-a7ebcae2e36d

import Mathlib
import Definitions.hex_a2.hex_fb.Def_MultidimBFM_SecondOpt

open MultidimBFM Finset

theorem solution {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ)
    (hv : IsValuation v) (B : ℝ) (hB : 0 ≤ B) (sel : Profile n k → Fin k × Finset (Fin n))
    (hsel : ∀ c, InClass C c → InSecondOptFamily owner v B c (sel c).1 (sel c).2 ∧
      ∀ i S, InSecondOptFamily owner v B c i S → totalCost owner c (sel c).2 ≤ totalCost owner c S)
    (c : Profile n k) (hc : InClass C c) :
    optSecond owner v B c ≤ v (sel c).2 := by
  obtain ⟨hfam, -⟩ := hsel c hc
  obtain ⟨-, hlt, hgt⟩ := hfam
  have key : ∀ j, j ≠ (sel c).1 → optI owner v B c j ≤ v (sel c).2 := by
    intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · exact hlt j h
    · exact (hgt j h).le
  unfold optSecond fmax
  split_ifs with h
  · apply Finset.sup'_le
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_offDiag] at hab
    obtain ⟨-, -, hne⟩ := hab
    by_cases ha : a = (sel c).1
    · have hb : b ≠ (sel c).1 := by rw [← ha]; exact Ne.symm hne
      exact (min_le_right _ _).trans (key b hb)
    · exact (min_le_left _ _).trans (key a ha)
  · exact hv.2 _
