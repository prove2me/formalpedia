-- Prove2me | solution 1 for AccelSGDGrowth.eq_4_15_4_16
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:31:53.882862+00:00
-- url     : https://prove2.me/submissions/771f0651-290e-45bf-90c6-d99751f47bad

import Mathlib
import Definitions.hex_5c.hex_73.Def_AccelSGDGrowth_ClassF
import Definitions.hex_2f.hex_47.Def_AccelSGDGrowth_IsDAMPlusRun
import Definitions.hex_b3.hex_e1.Def_AccelSGDGrowth_gapV
import Theorems.hex_70.hex_ca.Thm_AccelSGDGrowth_lemma_4_2
import Theorems.hex_80.hex_76.Thm_AccelSGDGrowth_eq_4_14

namespace AccelSGDGrowthEq415

open AccelSGDGrowth

theorem eq_4_15_4_16_impl {d : ℕ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → EuclideanSpace ℝ (Fin d)) (hrun : IsDAMPlusRun m a η x y z g)
    (k : ℕ) (hk : 1 ≤ k) :
    f (y (k + 1)) - f (x k) ≤
      (L * η k ^ 2 / 2 - η k) * ‖g k‖ ^ 2 + η k * inner ℝ (g k - gradient f (x k)) (g k) ∧
    cumWeight a k * gapV f m a x y g xstar (k + 1) -
        cumWeight a (k - 1) * gapV f m a x y g xstar k ≤
      -(cumWeight a k * η k * (1 - L * η k / 2)) * ‖g k‖ ^ 2 +
        cumWeight a k * η k * inner ℝ (g k - gradient f (x k)) (g k) +
        a k * inner ℝ (g k - gradient f (x k)) (xstar - gradient (phiStar m a x k) (z k)) +
        a k ^ 2 / (2 * (cumWeight a k * m)) * ‖g k‖ ^ 2 := by
  have h415 : f (y (k + 1)) - f (x k) ≤
      (L * η k ^ 2 / 2 - η k) * ‖g k‖ ^ 2 + η k * inner ℝ (g k - gradient f (x k)) (g k) := by
    have hsm := hf.2.1 (x k) (y (k + 1))
    have hdiff : y (k + 1) - x k = -(η k • g k) := by rw [(hrun k hk).2.2]; abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hsm
    have hin : inner ℝ (g k - gradient f (x k)) (g k) =
        ‖g k‖ ^ 2 - inner ℝ (gradient f (x k)) (g k) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hin]
    linarith
  refine ⟨h415, ?_⟩
  have hAk : 0 < cumWeight a k := by
    unfold cumWeight
    exact Finset.sum_pos (fun i hi => ha i (Finset.mem_Icc.mp hi).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  obtain ⟨h42a, h42b⟩ := lemma_4_2 hm hmL hf hxstar a η ha x y z g hrun k hk
  have h414 := (eq_4_14 hm a η ha x y z g hrun k hk).2
  have hdz : z (k + 1) - z k = -(a k • g k) := by rw [(hrun k hk).2.1]; abel
  rw [hdz, inner_neg_left, real_inner_smul_left] at h414
  have hmul415 : cumWeight a k * (f (y (k + 1)) - f (x k)) ≤
      -(cumWeight a k * η k * (1 - L * η k / 2)) * ‖g k‖ ^ 2 +
        cumWeight a k * η k * inner ℝ (g k - gradient f (x k)) (g k) := by
    have h := mul_le_mul_of_nonneg_left h415 hAk.le
    linarith
  have hinner_comb :
      a k * inner ℝ (gradient f (x k)) (gradient (phiStar m a x k) (z k) - x k) +
      a k * inner ℝ (g k - gradient f (x k)) xstar +
      a k * inner ℝ (gradient f (x k)) (x k) -
      a k * inner ℝ (g k) (gradient (phiStar m a x k) (z k)) =
      a k * inner ℝ (g k - gradient f (x k)) (xstar - gradient (phiStar m a x k) (z k)) := by
    rw [inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_left]; ring
  unfold gapV
  have halg : cumWeight a k * (f (y (k + 1)) - lowerL f m a x g xstar (k + 1)) -
        cumWeight a (k - 1) * (f (y k) - lowerL f m a x g xstar k) =
      (cumWeight a k * f (y (k + 1)) - cumWeight a (k - 1) * f (y k)) -
        (cumWeight a k * lowerL f m a x g xstar (k + 1) -
          cumWeight a (k - 1) * lowerL f m a x g xstar k) := by ring
  rw [halg]
  linarith [h42a, h42b, h414, hmul415, hinner_comb]

end AccelSGDGrowthEq415

open AccelSGDGrowth

theorem solution {d : ℕ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → EuclideanSpace ℝ (Fin d)) (hrun : IsDAMPlusRun m a η x y z g)
    (k : ℕ) (hk : 1 ≤ k) :
    f (y (k + 1)) - f (x k) ≤
      (L * η k ^ 2 / 2 - η k) * ‖g k‖ ^ 2 + η k * inner ℝ (g k - gradient f (x k)) (g k) ∧
    cumWeight a k * gapV f m a x y g xstar (k + 1) -
        cumWeight a (k - 1) * gapV f m a x y g xstar k ≤
      -(cumWeight a k * η k * (1 - L * η k / 2)) * ‖g k‖ ^ 2 +
        cumWeight a k * η k * inner ℝ (g k - gradient f (x k)) (g k) +
        a k * inner ℝ (g k - gradient f (x k)) (xstar - gradient (phiStar m a x k) (z k)) +
        a k ^ 2 / (2 * (cumWeight a k * m)) * ‖g k‖ ^ 2 :=
  AccelSGDGrowthEq415.eq_4_15_4_16_impl hm hmL hf hxstar a η ha x y z g hrun k hk
