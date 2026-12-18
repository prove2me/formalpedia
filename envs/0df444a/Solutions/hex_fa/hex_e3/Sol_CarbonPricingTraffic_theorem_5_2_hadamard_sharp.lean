-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_hadamard_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:18:21.513958+00:00
-- url     : https://prove2.me/submissions/591cd5b9-5012-47bf-950c-ff97ba10c316

import Mathlib

theorem solution (η : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (A : Matrix (Fin η) (Fin η) ℝ)
    (hA : ∀ i j, |A i j| ≤ μ) :
    |A.det| ≤ (Real.sqrt η * μ) ^ η ∧ (Real.sqrt η * μ) ^ η ≤ ((η : ℝ) * μ) ^ η ∧
    ((Real.sqrt η * μ) ^ η) ^ 2 = ((η : ℝ) * μ ^ 2) ^ η := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin η)) = η) := ⟨finrank_euclideanSpace_fin⟩
  set b := EuclideanSpace.basisFun (Fin η) ℝ with hb
  set v : Fin η → EuclideanSpace ℝ (Fin η) := fun j => WithLp.toLp 2 (fun i => A i j) with hv
  set o : Orientation ℝ (EuclideanSpace ℝ (Fin η)) (Fin η) := b.toBasis.orientation with ho
  have hdet : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have hcol : ∀ j, ‖v j‖ ≤ Real.sqrt η * μ := by
    intro j
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i, ‖(v j) i‖ ^ 2 ≤ (Real.sqrt η * μ) ^ 2 := by
      have h1 : ∑ i, ‖(v j) i‖ ^ 2 ≤ ∑ _i : Fin η, μ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simp only [hv, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg η)]
      exact h1
    calc Real.sqrt (∑ i, ‖(v j) i‖ ^ 2) ≤ Real.sqrt ((Real.sqrt η * μ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt η * μ := Real.sqrt_sq (by positivity)
  have had : |A.det| ≤ (Real.sqrt η * μ) ^ η := by
    have h1 := o.abs_volumeForm_apply_le v
    rw [o.volumeForm_robust' b v, hdet] at h1
    refine h1.trans ?_
    calc ∏ j, ‖v j‖ ≤ ∏ _j : Fin η, (Real.sqrt η * μ) :=
          Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hcol j)
      _ = (Real.sqrt η * μ) ^ η := by simp
  have hsq : Real.sqrt η ≤ η := by
    rcases Nat.eq_zero_or_pos η with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ η := by exact_mod_cast h
      calc Real.sqrt η ≤ Real.sqrt ((η : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = η := Real.sqrt_sq (by positivity)
  refine ⟨had, pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hsq hμ) η, ?_⟩
  rw [← pow_mul, mul_comm η 2, pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg η)]
