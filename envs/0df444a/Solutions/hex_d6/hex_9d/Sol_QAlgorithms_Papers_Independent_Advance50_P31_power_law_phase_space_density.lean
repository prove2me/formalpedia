-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P31.power_law_phase_space_density
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:17:15.502216+00:00
-- url     : https://prove2.me/submissions/c689a0be-dad9-4a94-9bfd-7549ec16e51d

import Definitions.hex_a7.hex_a9.Def_QAlgorithms_Papers_Independent_Advance50_P31

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
open QAlgorithms.Papers.Independent.Advance50.P31

lemma ple_nonneg (d : ℕ) (gamma m : ℝ) (hm : 0 < m) (w) :
    0 ≤ powerLawPhaseSpaceEnergy d gamma m w := by
  unfold powerLawPhaseSpaceEnergy
  have : 0 ≤ ‖w.2‖ ^ gamma := Real.rpow_nonneg (norm_nonneg _) _
  positivity

lemma ple_cont (d : ℕ) (gamma m : ℝ) (hgamma : 0 < gamma) :
    Continuous (powerLawPhaseSpaceEnergy d gamma m) := by
  unfold powerLawPhaseSpaceEnergy
  fun_prop (disch := exact hgamma.le)

lemma ple_scale (d : ℕ) (gamma m : ℝ) (hgamma : 0 < gamma) (hm : 0 < m) (E : ℝ) (hE : 0 < E)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    powerLawPhaseSpaceEnergy d gamma m
      (Prod.map (fun p => E ^ (1/2 : ℝ) • p) (fun x => E ^ gamma⁻¹ • x) w)
      = E * powerLawPhaseSpaceEnergy d gamma m w := by
  unfold powerLawPhaseSpaceEnergy
  simp only [Prod.map_fst, Prod.map_snd, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hE _)]
  rw [Real.mul_rpow (Real.rpow_nonneg hE.le _) (norm_nonneg _), Real.rpow_inv_rpow hE.le hgamma.ne',
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hE.le]
  norm_num
  ring

lemma ple_vol_scale (d : ℕ) (gamma m : ℝ) (hgamma : 0 < gamma) (hm : 0 < m) (E : ℝ) (hE : 0 < E) :
    volume {w | powerLawPhaseSpaceEnergy d gamma m w ≤ E} =
      ENNReal.ofReal (E ^ trapExponent d gamma) *
        volume {w | powerLawPhaseSpaceEnergy d gamma m w ≤ 1} := by
  set c1 : ℝ := E ^ (1/2 : ℝ)
  set c2 : ℝ := E ^ gamma⁻¹
  have hc1 : 0 < c1 := Real.rpow_pos_of_pos hE _
  have hc2 : 0 < c2 := Real.rpow_pos_of_pos hE _
  have hmeas : MeasurableSet {w | powerLawPhaseSpaceEnergy d gamma m w ≤ E} :=
    measurableSet_le (ple_cont d gamma m hgamma).measurable measurable_const
  have hφ : Measurable (Prod.map (fun p : EuclideanSpace ℝ (Fin d) => c1 • p)
      (fun x : EuclideanSpace ℝ (Fin d) => c2 • x)) :=
    (measurable_const_smul c1).prodMap (measurable_const_smul c2)
  have hpre : Prod.map (fun p : EuclideanSpace ℝ (Fin d) => c1 • p)
      (fun x : EuclideanSpace ℝ (Fin d) => c2 • x) ⁻¹'
        {w | powerLawPhaseSpaceEnergy d gamma m w ≤ E} =
      {w | powerLawPhaseSpaceEnergy d gamma m w ≤ 1} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_setOf_eq, c1, c2, ple_scale d gamma m hgamma hm E hE w]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hmap := (Measure.map_prod_map (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (measurable_const_smul c1)
      (measurable_const_smul c2))
  rw [Measure.map_addHaar_smul _ hc1.ne', Measure.map_addHaar_smul _ hc2.ne',
    Measure.prod_smul_left, Measure.prod_smul_right] at hmap
  have key := congrArg (fun μ => μ {w | powerLawPhaseSpaceEnergy d gamma m w ≤ E}) hmap
  simp only [Measure.smul_apply, smul_eq_mul] at key
  rw [Measure.map_apply hφ hmeas, hpre, ← Measure.volume_eq_prod] at key
  rw [← key]
  simp only [finrank_euclideanSpace_fin]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have : E ^ trapExponent d gamma * |(c1 ^ d)⁻¹| * |(c2 ^ d)⁻¹| = 1 := by
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    simp only [c1, c2, trapExponent]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hE.le, ← Real.rpow_mul hE.le,
      ← Real.rpow_neg hE.le, ← Real.rpow_neg hE.le, ← Real.rpow_add hE, ← Real.rpow_add hE]
    rw [show (d:ℝ) / gamma + d / 2 + -(1 / 2 * d) + -(gamma⁻¹ * d) = 0 by ring, Real.rpow_zero]
  rw [this, ENNReal.ofReal_one, one_mul]

lemma ple_F1_fin (d : ℕ) (gamma m : ℝ) (hgamma : 0 < gamma) (hm : 0 < m) :
    volume {w | powerLawPhaseSpaceEnergy d gamma m w ≤ 1} ≠ ∞ := by
  have hsub : {w | powerLawPhaseSpaceEnergy d gamma m w ≤ 1} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * m + 1) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro w hw
    simp only [Set.mem_setOf_eq, powerLawPhaseSpaceEnergy] at hw
    have h2 : 0 ≤ ‖w.2‖ ^ gamma := Real.rpow_nonneg (norm_nonneg _) _
    have h1 : ‖w.1‖ ^ 2 / (2 * m) ≤ 1 := by linarith
    rw [div_le_one (by positivity)] at h1
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg w.1]
    · simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hc
      push Not at hc
      have := Real.one_lt_rpow hc hgamma
      have : ‖w.1‖ ^ 2 / (2 * m) ≥ 0 := by positivity
      linarith
  refine ne_of_lt (lt_of_le_of_lt (measure_mono hsub) ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top

lemma ple_F1_pos (d : ℕ) (gamma m : ℝ) (hgamma : 0 < gamma) (hm : 0 < m) :
    volume {w | powerLawPhaseSpaceEnergy d gamma m w ≤ 1} ≠ 0 := by
  have ho : IsOpen {w | powerLawPhaseSpaceEnergy d gamma m w < 1} :=
    isOpen_lt (ple_cont d gamma m hgamma) continuous_const
  have hne : ({w | powerLawPhaseSpaceEnergy d gamma m w < 1} :
      Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨(0, 0), by simp [powerLawPhaseSpaceEnergy, Real.zero_rpow hgamma.ne']⟩
  have := ho.measure_pos (volume :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) hne
  refine (lt_of_lt_of_le this (measure_mono ?_)).ne'
  intro w hw; exact le_of_lt (Set.mem_setOf_eq ▸ hw)

lemma ple_F0 (d : ℕ) (hd : 0 < d) (gamma m : ℝ) (hgamma : 0 < gamma) (hm : 0 < m) :
    volume {w | powerLawPhaseSpaceEnergy d gamma m w ≤ 0} = 0 := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hsub : {w | powerLawPhaseSpaceEnergy d gamma m w ≤ 0} ⊆
      ({0} : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ := by
    intro w hw
    simp only [Set.mem_setOf_eq, powerLawPhaseSpaceEnergy] at hw
    have h2 : 0 ≤ ‖w.2‖ ^ gamma := Real.rpow_nonneg (norm_nonneg _) _
    have h1 : ‖w.1‖ ^ 2 / (2 * m) ≤ 0 := by linarith
    have : ‖w.1‖ ^ 2 ≤ 0 := by
      rwa [div_le_iff₀ (by positivity), zero_mul] at h1
    have : ‖w.1‖ = 0 := by nlinarith [norm_nonneg w.1]
    simp [norm_eq_zero.mp this]
  refine le_antisymm (le_trans (measure_mono hsub) ?_) (zero_le)
  rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

lemma ple_F (d : ℕ) (hd : 0 < d) (gamma m : ℝ) (hgamma : 0 < gamma) (hm : 0 < m) (E : ℝ)
    (hE : 0 ≤ E) :
    volume {w | powerLawPhaseSpaceEnergy d gamma m w ≤ E} =
      ENNReal.ofReal (E ^ trapExponent d gamma) *
        volume {w | powerLawPhaseSpaceEnergy d gamma m w ≤ 1} := by
  rcases hE.lt_or_eq with h | h
  · exact ple_vol_scale d gamma m hgamma hm E h
  · subst h
    have : 0 < trapExponent d gamma := by
      unfold trapExponent
      have : (0:ℝ) < d := by exact_mod_cast hd
      positivity
    rw [ple_F0 d hd gamma m hgamma hm, Real.zero_rpow this.ne', ENNReal.ofReal_zero, zero_mul]

theorem solution
    (d : ℕ) (hd : 0 < d) (gamma m : ℝ)
    (hgamma : 0 < gamma) (hm : 0 < m) :
    ∃ A : ℝ, 0 < A ∧ Measurable (powerLawPhaseSpaceEnergy d gamma m) ∧
      Measure.map (powerLawPhaseSpaceEnergy d gamma m) volume =
        volume.withDensity (fun energy : ℝ => ENNReal.ofReal
          (if 0 < energy then densityOfStates A (trapExponent d gamma) energy else 0)) := by
  set α := trapExponent d gamma with hα
  have hαpos : 0 < α := by
    rw [hα]; unfold trapExponent
    have : (0:ℝ) < d := by exact_mod_cast hd
    positivity
  set Hf := powerLawPhaseSpaceEnergy d gamma m with hHf
  have hHm : Measurable Hf := (ple_cont d gamma m hgamma).measurable
  set F1 := volume {w | Hf w ≤ 1} with hF1
  set C := F1.toReal with hC
  have hF1fin : F1 ≠ ∞ := ple_F1_fin d gamma m hgamma hm
  have hF1pos : F1 ≠ 0 := ple_F1_pos d gamma m hgamma hm
  have hCpos : 0 < C := ENNReal.toReal_pos hF1pos hF1fin
  have hF1eq : F1 = ENNReal.ofReal C := (ENNReal.ofReal_toReal hF1fin).symm
  have hF : ∀ E, 0 ≤ E → volume {w | Hf w ≤ E} = ENNReal.ofReal (E ^ α * C) := by
    intro E hE
    rw [ple_F d hd gamma m hgamma hm E hE, ← hF1, hF1eq, ← ENNReal.ofReal_mul
      (Real.rpow_nonneg hE _)]
  have hmeasS : ∀ E, MeasurableSet {w | Hf w ≤ E} := fun E =>
    measurableSet_le hHm measurable_const
  refine ⟨α * C, by positivity, hHm, ?_⟩
  have hind : (fun energy : ℝ => ENNReal.ofReal
      (if 0 < energy then densityOfStates (α * C) α energy else 0)) =
      (Set.Ioi (0:ℝ)).indicator (fun e => ENNReal.ofReal (densityOfStates (α * C) α e)) := by
    funext e
    by_cases he : 0 < e <;> simp [he, Set.indicator]
  rw [hind, withDensity_indicator measurableSet_Ioi]
  have hG : ∀ E, volume {w | Hf w ≤ E} = ENNReal.ofReal ((max E 0) ^ α * C) := by
    intro E
    rcases le_or_gt 0 E with h | h
    · rw [max_eq_left h]; exact hF E h
    · rw [max_eq_right h.le, Real.zero_rpow hαpos.ne', zero_mul, ENNReal.ofReal_zero]
      have : {w | Hf w ≤ E} = ∅ := by
        ext w; have := ple_nonneg d gamma m hm w
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        linarith
      rw [this, measure_empty]
  have key : ∀ a b : ℝ, a < b → Measure.map Hf volume (Set.Ioc a b) =
      ((volume.restrict (Set.Ioi (0:ℝ))).withDensity
        (fun e => ENNReal.ofReal (densityOfStates (α * C) α e))) (Set.Ioc a b) := by
    intro a b hab
    rw [Measure.map_apply hHm measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    have hpre : Hf ⁻¹' Set.Ioc a b = {w | Hf w ≤ b} \ {w | Hf w ≤ a} := by
      ext w; simp [Set.mem_Ioc, and_comm]
    have hsub : {w | Hf w ≤ a} ⊆ {w | Hf w ≤ b} := fun w hw =>
      le_trans (show Hf w ≤ a from hw) hab.le
    rw [hpre, measure_diff hsub (hmeasS a).nullMeasurableSet (by rw [hG]; exact ENNReal.ofReal_ne_top),
      hG, hG]
    have hset : Set.Ioc a b ∩ Set.Ioi (0:ℝ) = Set.Ioc (max a 0) (max b 0) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff, le_max_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, Or.inl h2⟩
      · rintro ⟨⟨h1, h3⟩, h2 | h2⟩
        · exact ⟨⟨h1, h2⟩, h3⟩
        · linarith
    rw [hset]
    set a' := max a 0
    set b' := max b 0
    have ha' : 0 ≤ a' := le_max_right _ _
    have hab' : a' ≤ b' := max_le_max hab.le le_rfl
    have hint : IntervalIntegrable (fun e => densityOfStates (α * C) α e) volume a' b' := by
      unfold densityOfStates
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab').mp hint)]
    · rw [← intervalIntegral.integral_of_le hab']
      unfold densityOfStates
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        show α - 1 + 1 = α by ring, ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      field_simp
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
      intro x hx
      unfold densityOfStates
      have : 0 < x := lt_of_le_of_lt ha' hx.1
      positivity
  refine Measure.ext_of_Ioc' _ _ ?_ key
  intro a b hab
  rw [Measure.map_apply hHm measurableSet_Ioc]
  refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := {w | Hf w ≤ b}) ?_) ?_)
  · intro w hw; exact hw.2
  · rw [hG]; exact ENNReal.ofReal_lt_top
