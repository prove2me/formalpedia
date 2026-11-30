-- Prove2me | solution 1 for LeastSquares.Z_supremum_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:35:52.923418+00:00
-- url     : https://prove2.me/submissions/5d4a5245-c6ff-41a5-845b-d5e7266fa1f0

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Theorems.hex_35.hex_20.Thm_LeastSquares_coefficient_euclidean_norm
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_d6.hex_46.Thm_LeastSquares_EmpiricalSpace_dist_nonneg
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (σ u : ℝ) (hσ : 0 < σ) (hu : 0 < u)
    (H : Set (X → ℝ)) (x : Fin n → X)
    (hne : (empiricalSphere n H u x).Nonempty)
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ g ∈ empiricalSphere n H u x, y = |σ / n * ∑ i, w i * g (x i)|}) :
    LipschitzWith (Real.toNNReal (σ * u / Real.sqrt n))
      (Z_supremum n σ H u x ∘ (EuclideanSpace.equiv (Fin n) ℝ)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v₁ v₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_nonneg : 0 ≤ σ * u / Real.sqrt n := by positivity
  rw [Real.coe_toNNReal _ hL_nonneg]
  -- Convert to Fin n → ℝ
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let w₁ := e v₁
  let w₂ := e v₂
  -- The key: dist on EuclideanSpace is L2 distance
  have h_dist_L2 : dist v₁ v₂ = Real.sqrt (∑ i, (w₁ i - w₂ i)^2) := by
    rw [EuclideanSpace.dist_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.dist_eq, sq_abs]
    rfl
  -- Z(u)(w₁) - Z(u)(w₂) ≤ sup_g |⟨w₁ - w₂, (σ/n) g⟩| ≤ ‖w₁ - w₂‖_L2 * L
  show dist (Z_supremum n σ H u x w₁) (Z_supremum n σ H u x w₂) ≤ _
  unfold Z_supremum
  -- For supremum of linear functions, |sup f(w₁) - sup f(w₂)| ≤ sup |f(w₁) - f(w₂)|
  -- ≤ sup_g ‖a_g‖ * ‖w₁ - w₂‖ ≤ L * ‖w₁ - w₂‖
  have h_diff : ∀ g : X → ℝ, |σ / n * ∑ i, w₁ i * g (x i)| - |σ / n * ∑ i, w₂ i * g (x i)| ≤
      |σ / n * ∑ i, (w₁ i - w₂ i) * g (x i)| := by
    intro g
    have h1 : σ / n * ∑ i, w₁ i * g (x i) - σ / n * ∑ i, w₂ i * g (x i) =
        σ / n * ∑ i, (w₁ i - w₂ i) * g (x i) := by
      rw [← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    calc |σ / n * ∑ i, w₁ i * g (x i)| - |σ / n * ∑ i, w₂ i * g (x i)|
        ≤ |σ / n * ∑ i, w₁ i * g (x i) - σ / n * ∑ i, w₂ i * g (x i)| :=
          abs_sub_abs_le_abs_sub _ _
      _ = |σ / n * ∑ i, (w₁ i - w₂ i) * g (x i)| := by rw [h1]
  -- Cauchy-Schwarz: |⟨w₁ - w₂, a_g⟩| ≤ ‖w₁ - w₂‖_L2 * ‖a_g‖_L2
  have h_cs : ∀ g ∈ empiricalSphere n H u x,
      |σ / n * ∑ i, (w₁ i - w₂ i) * g (x i)| ≤
      Real.sqrt (∑ i, (w₁ i - w₂ i)^2) * (σ * u / Real.sqrt n) := by
    intro g hg
    have hg_norm : empiricalNorm n (fun i => g (x i)) = u := hg.2
    have h_inner : σ / n * ∑ i, (w₁ i - w₂ i) * g (x i) =
        ∑ i, (w₁ i - w₂ i) * (σ / n * g (x i)) := by
      rw [Finset.mul_sum]
      congr 1
      ext i
      ring
    rw [h_inner]
    have h_cs_inner := abs_sum_le_sqrt_sq_mul_sqrt_sq (fun i => w₁ i - w₂ i) (fun i => σ / n * g (x i))
    calc |∑ i, (w₁ i - w₂ i) * (σ / n * g (x i))|
        ≤ Real.sqrt (∑ i, (w₁ i - w₂ i)^2) * Real.sqrt (∑ i, (σ / n * g (x i))^2) := h_cs_inner
      _ = Real.sqrt (∑ i, (w₁ i - w₂ i)^2) * (σ * u / Real.sqrt n) := by
          congr 1
          exact coefficient_euclidean_norm hn σ u hσ g x hg_norm
  -- Now bound dist
  rw [dist_eq_norm]
  -- Goal: ‖(⨆ g ∈ sphere, |..w₁..| ) - ⨆ g ∈ sphere, |..w₂..|‖ ≤ L * dist v₁ v₂
  rw [Real.norm_eq_abs]
  have hbdd₁ := hbdd w₁
  have hbdd₂ := hbdd w₂
  -- For each g on sphere, bound the individual term
  have h_each_bound : ∀ g ∈ empiricalSphere n H u x,
      |σ / n * ∑ i, w₁ i * g (x i)| ≤
      (⨆ h ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₂ i * h (x i)|) +
      σ * u / Real.sqrt n * dist v₁ v₂ := by
    intro g hg
    -- |f(w₁)| ≤ |f(w₂)| + |f(w₁) - f(w₂)| ≤ Z(w₂) + L * dist
    have h1 : |σ / n * ∑ i, w₁ i * g (x i)| ≤
        |σ / n * ∑ i, w₂ i * g (x i)| + |σ / n * ∑ i, (w₁ i - w₂ i) * g (x i)| := by
      have := abs_sub_abs_le_abs_sub (σ / n * ∑ i, w₁ i * g (x i)) (σ / n * ∑ i, w₂ i * g (x i))
      have h_eq : σ / n * ∑ i, w₁ i * g (x i) - σ / n * ∑ i, w₂ i * g (x i) =
          σ / n * ∑ i, (w₁ i - w₂ i) * g (x i) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      linarith [this, (h_diff g)]
    -- |f(w₂)| ≤ Z(w₂)
    have h2 : |σ / n * ∑ i, w₂ i * g (x i)| ≤
        ⨆ h ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₂ i * h (x i)| := by
      have hbdd₂' : BddAbove (Set.range fun h => ⨆ _ : h ∈ empiricalSphere n H u x,
          |σ / n * ∑ i, w₂ i * h (x i)|) := by
        use sSup {y | ∃ g ∈ empiricalSphere n H u x, y = |σ / n * ∑ i, w₂ i * g (x i)|}
        intro y hy
        obtain ⟨h, rfl⟩ := hy
        by_cases hh : h ∈ empiricalSphere n H u x
        · show (⨆ _ : h ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₂ i * h (x i)|) ≤ _
          rw [ciSup_pos hh]
          apply le_csSup hbdd₂
          exact ⟨h, hh, rfl⟩
        · show (⨆ _ : h ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₂ i * h (x i)|) ≤ _
          rw [ciSup_neg hh, Real.sSup_empty]
          apply Real.sSup_nonneg
          intro y ⟨g, _, hy⟩
          exact hy ▸ abs_nonneg _
      apply le_ciSup_of_le hbdd₂' g
      rw [ciSup_pos hg]
    -- |f(w₁-w₂)| ≤ L * dist
    have h3 : |σ / n * ∑ i, (w₁ i - w₂ i) * g (x i)| ≤ σ * u / Real.sqrt n * dist v₁ v₂ := by
      calc |σ / n * ∑ i, (w₁ i - w₂ i) * g (x i)|
          ≤ Real.sqrt (∑ i, (w₁ i - w₂ i)^2) * (σ * u / Real.sqrt n) := h_cs g hg
        _ = σ * u / Real.sqrt n * Real.sqrt (∑ i, (w₁ i - w₂ i)^2) := by ring
        _ = σ * u / Real.sqrt n * dist v₁ v₂ := by rw [← h_dist_L2]
    linarith
  -- Z(w₁) ≤ Z(w₂) + L * dist
  have h_sub₁ : (⨆ g ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₁ i * g (x i)|) ≤
      (⨆ g ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₂ i * g (x i)|) +
      σ * u / Real.sqrt n * dist v₁ v₂ := by
    apply ciSup_le
    intro g
    by_cases hg : g ∈ empiricalSphere n H u x
    · calc (⨆ _ : g ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₁ i * g (x i)|)
          = |σ / n * ∑ i, w₁ i * g (x i)| := ciSup_pos hg
        _ ≤ _ := h_each_bound g hg
    · simp only [ciSup_neg hg, Real.sSup_empty]
      apply add_nonneg
      · obtain ⟨g₀, hg₀⟩ := hne
        apply le_ciSup_of_le _ g₀
        · rw [ciSup_pos hg₀]
          exact abs_nonneg _
        · exact ⟨sSup {y | ∃ g ∈ empiricalSphere n H u x, y = |σ / n * ∑ i, w₂ i * g (x i)|},
            fun y ⟨h, heq⟩ => by
              rw [← heq]; dsimp only []
              by_cases hh : h ∈ empiricalSphere n H u x
              · rw [ciSup_pos hh]; apply le_csSup hbdd₂; exact ⟨h, hh, rfl⟩
              · rw [ciSup_neg hh, Real.sSup_empty]; apply Real.sSup_nonneg; intro y ⟨_, _, hy⟩; exact hy ▸ abs_nonneg _⟩
      · apply mul_nonneg hL_nonneg dist_nonneg
  -- Z(w₂) ≤ Z(w₁) + L * dist (by symmetry)
  have h_sub₂ : (⨆ g ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₂ i * g (x i)|) ≤
      (⨆ g ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₁ i * g (x i)|) +
      σ * u / Real.sqrt n * dist v₁ v₂ := by
    have h_dist_symm : dist v₁ v₂ = dist v₂ v₁ := dist_comm v₁ v₂
    rw [h_dist_symm]
    have h_dist_L2' : dist v₂ v₁ = Real.sqrt (∑ i, (w₂ i - w₁ i)^2) := by
      rw [EuclideanSpace.dist_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Real.dist_eq, sq_abs]
      rfl
    -- Similar to above, but with w₁ and w₂ swapped
    have h_each_bound' : ∀ g ∈ empiricalSphere n H u x,
        |σ / n * ∑ i, w₂ i * g (x i)| ≤
        (⨆ h ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₁ i * h (x i)|) +
        σ * u / Real.sqrt n * dist v₂ v₁ := by
      intro g hg
      have h1' : |σ / n * ∑ i, w₂ i * g (x i)| ≤
          |σ / n * ∑ i, w₁ i * g (x i)| + |σ / n * ∑ i, (w₂ i - w₁ i) * g (x i)| := by
        have := abs_sub_abs_le_abs_sub (σ / n * ∑ i, w₂ i * g (x i)) (σ / n * ∑ i, w₁ i * g (x i))
        have h_eq : σ / n * ∑ i, w₂ i * g (x i) - σ / n * ∑ i, w₁ i * g (x i) =
            σ / n * ∑ i, (w₂ i - w₁ i) * g (x i) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
        have h_diff' : |σ / n * ∑ i, w₂ i * g (x i)| - |σ / n * ∑ i, w₁ i * g (x i)| ≤
            |σ / n * ∑ i, (w₂ i - w₁ i) * g (x i)| := by
          calc |σ / n * ∑ i, w₂ i * g (x i)| - |σ / n * ∑ i, w₁ i * g (x i)|
              ≤ |σ / n * ∑ i, w₂ i * g (x i) - σ / n * ∑ i, w₁ i * g (x i)| :=
                abs_sub_abs_le_abs_sub _ _
            _ = |σ / n * ∑ i, (w₂ i - w₁ i) * g (x i)| := by rw [h_eq]
        linarith
      have h2' : |σ / n * ∑ i, w₁ i * g (x i)| ≤
          ⨆ h ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₁ i * h (x i)| := by
        have hbdd₁' : BddAbove (Set.range fun h => ⨆ _ : h ∈ empiricalSphere n H u x,
            |σ / n * ∑ i, w₁ i * h (x i)|) := by
          use sSup {y | ∃ g ∈ empiricalSphere n H u x, y = |σ / n * ∑ i, w₁ i * g (x i)|}
          intro y hy
          obtain ⟨h, heq⟩ := hy
          rw [← heq]; dsimp only []
          by_cases hh : h ∈ empiricalSphere n H u x
          · rw [ciSup_pos hh]; apply le_csSup hbdd₁; exact ⟨h, hh, rfl⟩
          · rw [ciSup_neg hh, Real.sSup_empty]; apply Real.sSup_nonneg; intro y ⟨_, _, hy⟩; exact hy ▸ abs_nonneg _
        apply le_ciSup_of_le hbdd₁' g
        rw [ciSup_pos hg]
      have h3' : |σ / n * ∑ i, (w₂ i - w₁ i) * g (x i)| ≤ σ * u / Real.sqrt n * dist v₂ v₁ := by
        have h_cs' : |σ / n * ∑ i, (w₂ i - w₁ i) * g (x i)| ≤
            Real.sqrt (∑ i, (w₂ i - w₁ i)^2) * (σ * u / Real.sqrt n) := by
          -- Use Cauchy-Schwarz (same as h_cs but with w₂ - w₁)
          have hg_norm : empiricalNorm n (fun i => g (x i)) = u := hg.2
          have h_inner : σ / n * ∑ i, (w₂ i - w₁ i) * g (x i) =
              ∑ i, (w₂ i - w₁ i) * (σ / n * g (x i)) := by
            rw [Finset.mul_sum]
            congr 1
            ext i
            ring
          rw [h_inner]
          have h_cs_inner := abs_sum_le_sqrt_sq_mul_sqrt_sq (fun i => w₂ i - w₁ i) (fun i => σ / n * g (x i))
          calc |∑ i, (w₂ i - w₁ i) * (σ / n * g (x i))|
              ≤ Real.sqrt (∑ i, (w₂ i - w₁ i)^2) * Real.sqrt (∑ i, (σ / n * g (x i))^2) := h_cs_inner
            _ = Real.sqrt (∑ i, (w₂ i - w₁ i)^2) * (σ * u / Real.sqrt n) := by
                congr 1
                exact coefficient_euclidean_norm hn σ u hσ g x hg_norm
        calc |σ / n * ∑ i, (w₂ i - w₁ i) * g (x i)|
            ≤ Real.sqrt (∑ i, (w₂ i - w₁ i)^2) * (σ * u / Real.sqrt n) := h_cs'
          _ = σ * u / Real.sqrt n * Real.sqrt (∑ i, (w₂ i - w₁ i)^2) := by ring
          _ = σ * u / Real.sqrt n * dist v₂ v₁ := by rw [← h_dist_L2']
      linarith
    apply ciSup_le
    intro g
    by_cases hg : g ∈ empiricalSphere n H u x
    · calc (⨆ _ : g ∈ empiricalSphere n H u x, |σ / n * ∑ i, w₂ i * g (x i)|)
          = |σ / n * ∑ i, w₂ i * g (x i)| := ciSup_pos hg
        _ ≤ _ := h_each_bound' g hg
    · simp only [ciSup_neg hg, Real.sSup_empty]
      apply add_nonneg
      · obtain ⟨g₀, hg₀⟩ := hne
        apply le_ciSup_of_le _ g₀
        · rw [ciSup_pos hg₀]
          exact abs_nonneg _
        · exact ⟨sSup {y | ∃ g ∈ empiricalSphere n H u x, y = |σ / n * ∑ i, w₁ i * g (x i)|},
            fun y ⟨h, heq⟩ => by
              rw [← heq]; dsimp only []
              by_cases hh : h ∈ empiricalSphere n H u x
              · rw [ciSup_pos hh]; apply le_csSup hbdd₁; exact ⟨h, hh, rfl⟩
              · rw [ciSup_neg hh, Real.sSup_empty]; apply Real.sSup_nonneg; intro y ⟨_, _, hy⟩; exact hy ▸ abs_nonneg _⟩
      · apply mul_nonneg hL_nonneg dist_nonneg
  -- Combine to get |Z(w₁) - Z(w₂)| ≤ L * dist
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · linarith

where
  abs_sum_le_sqrt_sq_mul_sqrt_sq (a b : Fin n → ℝ) :
      |∑ i, a i * b i| ≤ Real.sqrt (∑ i, (a i)^2) * Real.sqrt (∑ i, (b i)^2) := by
    -- Cauchy-Schwarz inequality (direct form from Mathlib)
    rw [abs_le]
    constructor
    · -- -√... ≤ ∑ a i * b i
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -a i) b
      simp_rw [neg_mul, sum_neg_distrib, neg_sq] at h
      linarith
    · -- ∑ a i * b i ≤ √...
      exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
end LeastSquares
