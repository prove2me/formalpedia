-- Prove2me | solution 1 for GL2QFT.Circuits.readoutProbability_stability
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T16:47:00.40937+00:00
-- url     : https://prove2.me/submissions/4723f6f3-7868-47ea-81f7-a79a0fc6b184

import Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling ShorCleanSemanticsRL ShorCleanCodesRL


theorem solution
    {K A : Type} [Fintype K] [Fintype A] (read : K → A) (answer : A)
    (v z : EuclideanSpace ℂ K) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    |badMass read answer v - badMass read answer z| ≤ 2 * ‖v - z‖ := by
  let F : EuclideanSpace ℂ K → EuclideanSpace ℂ K := fun s =>
    WithLp.toLp 2 (fun j => if read j = answer then 0 else s j)
  have mass (s : EuclideanSpace ℂ K) : badMass read answer s = ‖F s‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, badMass]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : read j = answer <;> simp [F,h]
  have proj (s : EuclideanSpace ℂ K) : ‖F s‖ ≤ ‖s‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : read j = answer <;> simp [F,h]
  have sub : F v - F z = F (v-z) := by
    apply WithLp.ofLp_injective
    funext j
    by_cases h : read j = answer <;> simp [F,h,PiLp.sub_apply]
  have hdiff := (abs_norm_sub_norm_le (F v) (F z)).trans (sub ▸ proj (v-z))
  have hsum : ‖F v‖ + ‖F z‖ ≤ 2 := by linarith [proj v, proj z]
  rw [mass, mass, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
