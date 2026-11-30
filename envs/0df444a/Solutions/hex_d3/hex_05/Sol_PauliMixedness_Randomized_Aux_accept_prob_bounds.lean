-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.accept_prob_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:07:05.541462+00:00
-- url     : https://prove2.me/submissions/02c2c2f0-07a1-448a-81cc-e1f869d31173

import Definitions.hex_b5.hex_e9.Def_PauliMixedness_Randomized_Protocol

open PauliMixedness.Randomized

namespace PMAux.PC

lemma mass_nonneg {Ω : Type*} (p : PMF Ω) (x : Ω) : 0 ≤ mass p x := ENNReal.toReal_nonneg

lemma sum_mass {Ω : Type*} [Fintype Ω] (p : PMF Ω) : ∑ x, mass p x = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x)]
  have := p.tsum_coe
  rw [tsum_fintype] at this
  rw [this]; simp

lemma sum_prod_outcome {N n : ℕ} (ρ : Operator N) (h1 : ∀ P : Setting N, ∑ x, outcomeMass ρ P x = 1)
    (s : Schedule N n) : ∑ x : Fin n → Cube N, ∏ j, outcomeMass ρ (s j) (x j) = 1 := by
  rw [← Fintype.prod_sum (fun j y => outcomeMass ρ (s j) y)]
  simp [h1]

end PMAux.PC

open PMAux.PC in
theorem solution {N n : ℕ} (A : PauliProtocol N n) (ρ : Operator N)
    (h0 : ∀ P x, 0 ≤ outcomeMass ρ P x) (h1 : ∀ P : Setting N, ∑ x, outcomeMass ρ P x = 1) :
    0 ≤ acceptProbability A ρ ∧ acceptProbability A ρ ≤ 1 := by
  unfold acceptProbability
  have hin : ∀ s : Schedule N n, 0 ≤ ∑ x : Fin n → Cube N, (∏ j, outcomeMass ρ (s j) (x j)) *
      ((A.accept s x : ℝ)) ∧ ∑ x : Fin n → Cube N, (∏ j, outcomeMass ρ (s j) (x j)) *
      ((A.accept s x : ℝ)) ≤ 1 := by
    intro s
    constructor
    · exact Finset.sum_nonneg (fun x _ => mul_nonneg (Finset.prod_nonneg (fun j _ => h0 _ _))
        (A.accept s x).2.1)
    · calc _ ≤ ∑ x : Fin n → Cube N, (∏ j, outcomeMass ρ (s j) (x j)) := by
            apply Finset.sum_le_sum; intro x _
            exact mul_le_of_le_one_right (Finset.prod_nonneg (fun j _ => h0 _ _)) (A.accept s x).2.2
        _ = 1 := sum_prod_outcome ρ h1 s
  constructor
  · exact Finset.sum_nonneg (fun s _ => mul_nonneg (mass_nonneg _ _) (hin s).1)
  · calc _ ≤ ∑ s, mass A.scheduleLaw s := by
          apply Finset.sum_le_sum; intro s _
          exact mul_le_of_le_one_right (mass_nonneg _ _) (hin s).2
      _ = 1 := sum_mass _
