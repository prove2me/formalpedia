-- Prove2me | solution 1 for FoundationsRL.LinUCB.confidence_ellipsoid_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:21:57.872133+00:00
-- url     : https://prove2.me/submissions/cf4118e3-cb65-4ab9-97e1-3a48f58057c6

import Mathlib
import Definitions.hex_4b.hex_f7.Def_FoundationsRL_LinUCB_linearClass
import Definitions.hex_b4.hex_f7.Def_FoundationsRL_LinUCB_confidenceSet
import Definitions.hex_f8.hex_c7.Def_FoundationsRL_LinUCB_IsLinUCB
import Definitions.hex_82.hex_89.Def_FoundationsRL_LinUCB_LinearSetting
import Theorems.hex_0d.hex_d4.Thm_FoundationsRL_LinUCB_lemma_10

open MeasureTheory ProbabilityTheory Matrix FoundationsRL.LinUCB

theorem X10EF.quad {d : ℕ} (b : ℕ → Fin d → ℝ) (t : ℕ) (y : Fin d → ℝ) :
    y ⬝ᵥ ((∑ s ∈ Finset.range t, vecMulVec (b s) (b s)) *ᵥ y) =
      ∑ s ∈ Finset.range t, (y ⬝ᵥ b s) ^ 2 := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm y (b s),
    sq]

theorem X10EF.ellip_sigma {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} {Mstar : Kernel (X × Act) ℝ} {d : ℕ}
    (ϕ : X → Act → Fin d → ℝ) (R : ContextualBanditRun P Mstar) (t : ℕ) (ω : Ω)
    (v : Fin d → ℝ) :
    ellipNormSq (designMatrix ϕ R t ω - 1) v =
      ∑ i ∈ Finset.range t, (v ⬝ᵥ ϕ (R.x i ω) (R.act i ω)) ^ 2 := by
  unfold ellipNormSq designMatrix
  rw [add_sub_cancel_right, X10EF.quad (fun i => ϕ (R.x i ω) (R.act i ω))]

theorem X10EF.ellip_tilde {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} {Mstar : Kernel (X × Act) ℝ} {d : ℕ}
    (ϕ : X → Act → Fin d → ℝ) (R : ContextualBanditRun P Mstar) (t : ℕ) (ω : Ω)
    (v : Fin d → ℝ) :
    ellipNormSq (designMatrix ϕ R t ω) v =
      ellipNormSq (designMatrix ϕ R t ω - 1) v + v ⬝ᵥ v := by
  unfold ellipNormSq
  conv_lhs => rw [show designMatrix ϕ R t ω = (designMatrix ϕ R t ω - 1) + 1 by abel]
  rw [add_mulVec, one_mulVec, dotProduct_add]

theorem X10EF.norm_sub_le {d : ℕ} (u w : Fin d → ℝ) :
    (u - w) ⬝ᵥ (u - w) ≤ 2 * (u ⬝ᵥ u) + 2 * (w ⬝ᵥ w) := by
  simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (u j + w j)]

theorem X10EF.sum_sub_sq_le {t : ℕ} (a b : ℕ → ℝ) :
    ∑ i ∈ Finset.range t, (a i - b i) ^ 2 ≤
      2 * ∑ i ∈ Finset.range t, a i ^ 2 + 2 * ∑ i ∈ Finset.range t, b i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (a j + b j)]

theorem solution {Ω X Act : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [MeasurableSpace Act] (P : Measure Ω) [IsProbabilityMeasure P]
    (Mstar : Kernel (X × Act) ℝ) [IsMarkovKernel Mstar] {d : ℕ}
    (Θ : Set (Fin d → ℝ)) (ϕ : X → Act → Fin d → ℝ) (θstar : Fin d → ℝ)
    (hset : LinearSetting Mstar Θ ϕ θstar) (hF : (linearClass Θ ϕ).Finite)
    (T : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (β : ℝ) (hβ : β = 8 * Real.log ((linearClass Θ ϕ).ncard / δ))
    (R : ContextualBanditRun P Mstar) (thetaHat : ℕ → Ω → Fin d → ℝ)
    (hrun : IsLinUCB Θ ϕ β T R thetaHat) :
    P {ω | ∃ t < T,
        (∃ θ ∈ Θ, linearFunction ϕ θ ∈ confidenceSet (linearClass Θ ϕ) R β t ω ∧
          4 * β < ellipNormSq (designMatrix ϕ R t ω - 1) (θ - θstar)) ∨
        (∃ θ ∈ Θ, ellipNormSq (designMatrix ϕ R t ω - 1) (θ - θstar) ≤ 4 * β ∧
          16 * β + 4 < ellipNormSq (designMatrix ϕ R t ω) (θ - thetaHat t ω))} ≤
      ENNReal.ofReal δ := by
  have hstar_eq : meanReward Mstar = linearFunction ϕ θstar := by
    funext x a; exact hset.realizable x a
  have hmeasθ : ∀ θ : Fin d → ℝ, Measurable fun z : X × Act => linearFunction ϕ θ z.1 z.2 := by
    intro θ
    unfold linearFunction dotProduct
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp hset.measurable_feature)
  have hmeas : ∀ f ∈ linearClass Θ ϕ, Measurable fun z : X × Act => f z.1 z.2 := by
    rintro f ⟨θ, -, rfl⟩; exact hmeasθ θ
  have hrange : ∀ f ∈ linearClass Θ ϕ, ∀ x a, f x a ∈ Set.Icc (0 : ℝ) 1 := by
    rintro f ⟨θ, hθ, rfl⟩ x a; exact hset.class_range θ hθ x a
  have hstar : meanReward Mstar ∈ linearClass Θ ϕ := by
    rw [hstar_eq]; exact Set.mem_image_of_mem _ hset.star_mem
  have hcard : 1 ≤ ((linearClass Θ ϕ).ncard : ℝ) := by
    have : 0 < (linearClass Θ ϕ).ncard := (Set.ncard_pos hF).2 ⟨_, hstar⟩
    exact_mod_cast this
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    have : 1 ≤ ((linearClass Θ ϕ).ncard : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]; linarith
    have := Real.log_nonneg this
    linarith
  refine le_trans (measure_mono ?_) (lemma_10 P Mstar hset.reward_range (linearClass Θ ϕ) hF
    hmeas hrange hstar R T δ hδ0 hδ1 β hβ)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hno
  push Not at hno
  -- key: functions in the confidence set have small Σ-norm distance to θstar
  have key : ∀ t < T, ∀ θ ∈ Θ, linearFunction ϕ θ ∈ confidenceSet (linearClass Θ ϕ) R β t ω →
      ellipNormSq (designMatrix ϕ R t ω - 1) (θ - θstar) ≤ 4 * β := by
    intro t ht θ hθ hconf
    have h := hno.2 t ht _ hconf
    rw [X10EF.ellip_sigma]
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun i hi => ?_
    have hit : i < T := lt_trans (Finset.mem_range.1 hi) ht
    rw [hrun.dirac i hit, hstar_eq, integral_dirac']
    · simp only [linearFunction, sub_dotProduct]
    · have hm : Measurable fun a : Act =>
          (linearFunction ϕ θ (R.x i ω) a - linearFunction ϕ θstar (R.x i ω) a) ^ 2 := by
        have h1 := (hmeasθ θ).comp (measurable_prodMk_left (m := inferInstance) (x := R.x i ω))
        have h2 := (hmeasθ θstar).comp
          (measurable_prodMk_left (m := inferInstance) (x := R.x i ω))
        exact (h1.sub h2).pow_const 2
      exact hm.stronglyMeasurable
  obtain ⟨t, ht, hdis⟩ := hω
  rcases hdis with ⟨θ, hθ, hconf, hlt⟩ | ⟨θ, hθ, hle, hlt⟩
  · exact absurd (key t ht θ hθ hconf) (not_le.2 hlt)
  · have hhat : thetaHat t ω ∈ Θ := hrun.thetaHat_mem t ht ω
    have hconfhat : linearFunction ϕ (thetaHat t ω) ∈
        confidenceSet (linearClass Θ ϕ) R β t ω := by
      refine ⟨Set.mem_image_of_mem _ hhat, ?_⟩
      rintro g ⟨θ', hθ', rfl⟩
      have := hrun.thetaHat_min t ht ω θ' hθ'
      linarith
    have hk := key t ht _ hhat hconfhat
    rw [X10EF.ellip_sigma] at hk hle
    rw [X10EF.ellip_tilde, X10EF.ellip_sigma] at hlt
    have h1 : ∑ i ∈ Finset.range t, ((θ - thetaHat t ω) ⬝ᵥ ϕ (R.x i ω) (R.act i ω)) ^ 2 ≤
        16 * β := by
      have e : ∀ i, (θ - thetaHat t ω) ⬝ᵥ ϕ (R.x i ω) (R.act i ω) =
          (θ - θstar) ⬝ᵥ ϕ (R.x i ω) (R.act i ω) -
            (thetaHat t ω - θstar) ⬝ᵥ ϕ (R.x i ω) (R.act i ω) := by
        intro i; simp only [sub_dotProduct]; ring
      simp only [e]
      refine (X10EF.sum_sub_sq_le _ _).trans ?_
      linarith
    have h2 : (θ - thetaHat t ω) ⬝ᵥ (θ - thetaHat t ω) ≤ 4 := by
      refine (X10EF.norm_sub_le _ _).trans ?_
      have := hset.theta_ball θ hθ
      have := hset.theta_ball _ hhat
      linarith
    linarith
