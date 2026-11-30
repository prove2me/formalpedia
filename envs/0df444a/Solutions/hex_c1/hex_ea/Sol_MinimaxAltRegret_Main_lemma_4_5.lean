-- Prove2me | solution 1 for MinimaxAltRegret.Main.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:11:11.410245+00:00
-- url     : https://prove2.me/submissions/a57413ee-7e18-4734-8b61-3bdcc10e9fcc

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main

lemma C45_vol {d : ℕ} {X : Set (Point d)} (hX : convexBody X) :
    0 < volume X ∧ volume X < ⊤ := by
  obtain ⟨hc, _, hi⟩ := hX
  refine ⟨?_, hc.measure_lt_top⟩
  obtain ⟨x, hx⟩ := hi
  have := (isOpen_interior).measure_pos (μ := volume) ⟨x, hx⟩
  exact lt_of_lt_of_le this (measure_mono interior_subset)

lemma C45_aesm {d : ℕ} {X : Set (Point d)} (hX : convexBody X) {g : Point d → ℝ}
    (hg : ConvexOn ℝ X g) : AEStronglyMeasurable g (bodyMeasure X) := by
  have hae : interior X =ᵐ[volume] X := by
    refine (ae_eq_set).2 ⟨?_, ?_⟩
    · simp [Set.sdiff_eq_empty.2 interior_subset]
    · apply measure_mono_null _ (hX.2.1.addHaar_frontier volume)
      intro x hx
      exact ⟨subset_closure hx.1, hx.2⟩
  unfold bodyMeasure
  rw [← Measure.restrict_congr_set hae]
  exact (hg.continuousOn_interior).aestronglyMeasurable isOpen_interior.measurableSet

lemma C45_score {d T : ℕ} (f : ℕ → Point d → ℝ) (x : Point d) :
    continuousScore T f (T+1) x = -2 * ∑ t ∈ Finset.range T, f t x := by
  simp only [continuousScore, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun s => continuousPrevious T f s x),
    Finset.sum_range_succ (fun s => continuousPadded T f s x)]
  have h1 : ∀ s ∈ Finset.range T, continuousPadded T f s x = f s x := by
    intro s hs; simp [continuousPadded, Finset.mem_range.mp hs]
  have h2 : ∀ s ∈ Finset.range T, continuousPrevious T f (s+1) x = f s x := by
    intro s hs; simp [continuousPrevious, continuousPadded, Finset.mem_range.mp hs]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp [continuousPrevious, continuousPadded]
  ring

theorem C_lemma_4_5 (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) (u : Point d) (hu : u ∈ X)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    continuousScore T f (T+1) u - 4*(T : ℝ)*δ -
      ((d : ℝ)/(1/10))*Real.log (1/δ) ≤
      continuousF X (1/10) (continuousScore T f (T+1)) := by
  set R := continuousScore T f (T+1) with hRdef
  have hR : ∀ x, R x = -2 * ∑ t ∈ Finset.range T, f t x := fun x => C45_score f x
  obtain ⟨hv0, hvt⟩ := C45_vol hX
  have : IsFiniteMeasure (bodyMeasure X) := by
    unfold bodyMeasure; exact isFiniteMeasure_restrict.2 hvt.ne
  -- measurability and boundedness
  have hRm : AEStronglyMeasurable R (bodyMeasure X) := by
    have : R = fun x => -2 * ∑ t ∈ Finset.range T, f t x := funext hR
    rw [this]
    refine AEStronglyMeasurable.const_mul ?_ _
    exact Finset.aestronglyMeasurable_fun_sum _ (fun t ht =>
      C45_aesm hX (hf t (Finset.mem_range.mp ht)).1)
  have hRb : ∀ x ∈ X, |R x| ≤ 2 * T := by
    intro x hx
    rw [hR]
    have : |∑ t ∈ Finset.range T, f t x| ≤ T := by
      calc |∑ t ∈ Finset.range T, f t x| ≤ ∑ t ∈ Finset.range T, |f t x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.range T, (1:ℝ) := by
            apply Finset.sum_le_sum; intro t ht
            have := (hf t (Finset.mem_range.mp ht)).2 x hx
            exact abs_le.2 ⟨this.1, this.2⟩
        _ = T := by simp
    rw [abs_mul]; norm_num; linarith
  set g : Point d → ℝ := fun x => Real.exp ((1/10) * R x) with hg
  have hgi : Integrable g (bodyMeasure X) := by
    refine Integrable.mono' (integrable_const (Real.exp ((1/10) * (2*T)))) ?_ ?_
    · exact (Real.continuous_exp.comp_aestronglyMeasurable (hRm.const_mul _))
    · unfold bodyMeasure
      refine (ae_restrict_mem₀ ?_).mono ?_
      · exact (hX.1.isClosed.measurableSet).nullMeasurableSet
      intro x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have := (abs_le.1 (hRb x hx)).2
      linarith
  -- shrunk copy
  set A := AffineMap.homothety u δ '' X with hA
  have hAX : A ⊆ X := by
    rintro y ⟨a, ha, rfl⟩
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    exact hX.2.1.add_smul_sub_mem hu ha ⟨hδ.le, hδ1.le⟩
  have hAm : MeasurableSet A :=
    (hX.1.image (AffineMap.homothety_continuous u δ)).isClosed.measurableSet
  have hvolA : volume.real A = δ ^ d * volume.real X := by
    simp only [Measure.real, hA, Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hδ d)]
  have hlow : ∀ y ∈ A, R u - 4 * T * δ ≤ R y := by
    rintro y ⟨a, ha, rfl⟩
    rw [hR, hR]
    have key : ∀ t ∈ Finset.range T, f t (AffineMap.homothety u δ a) ≤ f t u + 2 * δ := by
      intro t ht
      have hc := (hf t (Finset.mem_range.mp ht)).1.2 hu ha (by linarith : (0:ℝ) ≤ 1 - δ)
        hδ.le (by ring)
      have e : (1 - δ) • u + δ • a = AffineMap.homothety u δ a := by
        rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
        abel
      rw [e] at hc
      have b1 := (hf t (Finset.mem_range.mp ht)).2 a ha
      have b2 := (hf t (Finset.mem_range.mp ht)).2 u hu
      simp only [smul_eq_mul] at hc
      nlinarith [b1.1, b1.2, b2.1, b2.2]
    have := Finset.sum_le_sum key
    rw [Finset.sum_add_distrib] at this
    simp at this
    nlinarith
  -- integral lower bound
  have hint : volume.real A * Real.exp ((1/10) * (R u - 4 * T * δ)) ≤ ∫ x, g x ∂bodyMeasure X := by
    unfold bodyMeasure
    calc volume.real A * Real.exp ((1/10) * (R u - 4 * T * δ))
        = ∫ x in A, Real.exp ((1/10) * (R u - 4 * T * δ)) ∂volume := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in A, g x ∂volume := by
          apply setIntegral_mono_on (integrableOn_const ((measure_mono hAX).trans_lt hvt).ne)
            (hgi.mono_measure (Measure.restrict_mono hAX le_rfl)) hAm
          intro y hy
          exact Real.exp_le_exp.2 (by have := hlow y hy; linarith)
      _ ≤ ∫ x in X, g x ∂volume := by
          apply setIntegral_mono_set hgi
          · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
          · exact Filter.Eventually.of_forall hAX
  have hVX : 0 < volume.real X := ENNReal.toReal_pos hv0.ne' hvt.ne
  -- conclude
  unfold continuousF
  have hvX : (volume X).toReal = volume.real X := rfl
  rw [hvX]
  rw [hvolA] at hint
  have hpos : 0 < δ ^ d * volume.real X * Real.exp ((1/10) * (R u - 4 * T * δ)) := by positivity
  have hlog := Real.log_le_log (div_pos hpos hVX) (div_le_div_of_nonneg_right hint hVX.le)
  have e2 : δ ^ d * volume.real X * Real.exp ((1/10) * (R u - 4 * T * δ)) / volume.real X
      = δ ^ d * Real.exp ((1/10) * (R u - 4 * T * δ)) := by field_simp
  rw [e2, Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hlog
  have e3 : Real.log (1/δ) = - Real.log δ := by rw [one_div, Real.log_inv]
  rw [e3, le_div_iff₀ (by norm_num : (0:ℝ) < 1/10)]
  have : ((d:ℝ) / (1/10)) * -Real.log δ = -10 * (d * Real.log δ) := by ring
  rw [this]
  nlinarith

end MinimaxAltRegret.Main

open MinimaxAltRegret.Main in
theorem solution (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) (u : Point d) (hu : u ∈ X)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    continuousScore T f (T+1) u - 4*(T : ℝ)*δ -
      ((d : ℝ)/(1/10))*Real.log (1/δ) ≤
      continuousF X (1/10) (continuousScore T f (T+1)) :=
  C_lemma_4_5 d T hd hT X hX f hf u hu δ hδ hδ1
