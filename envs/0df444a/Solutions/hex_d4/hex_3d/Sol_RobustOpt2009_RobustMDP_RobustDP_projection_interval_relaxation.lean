-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.projection_interval_relaxation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:01:57.584121+00:00
-- url     : https://prove2.me/submissions/a9b5eff1-4951-4c97-a835-583afdb25b50

import Mathlib

theorem solution {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty)
    (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    let lo : Fin n → ℝ := fun j => sInf ((fun p : Fin n → ℝ => p j) '' S)
    let hi : Fin n → ℝ := fun j => sSup ((fun p : Fin n → ℝ => p j) '' S)
    let B : Set (Fin n → ℝ) := {p | (∀ j, lo j ≤ p j ∧ p j ≤ hi j) ∧ ∑ j, p j = 1}
    S ⊆ B ∧ (∀ j, 0 ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ 1) ∧ B ⊆ stdSimplex ℝ (Fin n) ∧
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) ≤
        sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' B) := by
  intro lo hi B
  have hle1 : ∀ p ∈ stdSimplex ℝ (Fin n), ∀ j, p j ≤ 1 := fun p hp j => by
    rw [← hp.2]; exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)
  have hbb : ∀ j, BddBelow ((fun p : Fin n → ℝ => p j) '' S) := fun j =>
    ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hS hp).1 j⟩
  have hba : ∀ j, BddAbove ((fun p : Fin n → ℝ => p j) '' S) := fun j =>
    ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact hle1 p (hS hp) j⟩
  have hSB : S ⊆ B := fun p hp =>
    ⟨fun j => ⟨csInf_le (hbb j) ⟨p, hp, rfl⟩, le_csSup (hba j) ⟨p, hp, rfl⟩⟩, (hS hp).2⟩
  have hlo0 : ∀ j, 0 ≤ lo j := fun j =>
    le_csInf (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact (hS hp).1 j)
  have hBΔ : B ⊆ stdSimplex ℝ (Fin n) := fun p hp =>
    ⟨fun j => le_trans (hlo0 j) (hp.1 j).1, hp.2⟩
  obtain ⟨p0, hp0⟩ := hne
  refine ⟨hSB, fun j => ⟨hlo0 j, le_trans ((hSB hp0).1 j).1 ((hSB hp0).1 j).2, ?_⟩, hBΔ, ?_⟩
  · exact csSup_le (Set.Nonempty.image _ ⟨p0, hp0⟩)
      (by rintro _ ⟨p, hp, rfl⟩; exact hle1 p (hS hp) j)
  · apply csSup_le_csSup
    · refine ⟨∑ j, |v j|, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hp' := hBΔ hp
      refine Finset.sum_le_sum fun j _ => ?_
      calc p j * v j ≤ p j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) (hp'.1 j)
        _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right (hle1 p hp' j) (abs_nonneg _)
        _ = |v j| := one_mul _
    · exact Set.Nonempty.image _ ⟨p0, hp0⟩
    · exact Set.image_mono hSB
