-- Prove2me | solution 1 for SuperPareto.step_d_scaling
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:37:15.381731+00:00
-- url     : https://prove2.me/submissions/dbff274c-6909-420a-8c87-b953095fcc8e

import Mathlib
import Definitions.hex_f5.hex_86.Def_SuperPareto_IsRegularSuperPareto
import Definitions.hex_31.hex_4b.Def_SuperPareto_invSurv

open MeasureTheory ProbabilityTheory

lemma superPareto_pareto_scale (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (B : Set ℝ)
    (hB : MeasurableSet B) :
    ENNReal.ofReal c * paretoMeasure 1 1 B ≤ paretoMeasure 1 1 ((fun y => c * y) ⁻¹' B) := by
  have hmB : MeasurableSet ((fun y => c * y) ⁻¹' B) := (measurable_const_mul c) hB
  rw [paretoMeasure, withDensity_apply _ hB, withDensity_apply _ hmB]
  rw [← lintegral_indicator hB, ← lintegral_indicator hmB]
  have hcv : ∀ h : ℝ → ENNReal, Measurable h →
      ∫⁻ y, h (c * y) = ENNReal.ofReal |c⁻¹| * ∫⁻ x, h x := by
    intro h hh
    rw [← lintegral_map hh (measurable_const_mul c), Real.map_volume_mul_left hc0.ne',
      lintegral_smul_measure]
    rfl
  have hmeas : Measurable (B.indicator (paretoPDF 1 1)) :=
    (measurable_paretoPDFReal 1 1).ennreal_ofReal.indicator hB
  have key := hcv _ hmeas
  have habs : ENNReal.ofReal |c⁻¹| * ENNReal.ofReal c = 1 := by
    rw [abs_of_pos (inv_pos.mpr hc0), ← ENNReal.ofReal_mul (inv_pos.mpr hc0).le,
      inv_mul_cancel₀ hc0.ne', ENNReal.ofReal_one]
  have hx : ∫⁻ x, B.indicator (paretoPDF 1 1) x =
      ENNReal.ofReal c * ∫⁻ y, B.indicator (paretoPDF 1 1) (c * y) := by
    rw [key, ← mul_assoc, mul_comm (ENNReal.ofReal c), habs, one_mul]
  rw [hx, ← mul_assoc, ← lintegral_const_mul _
    (f := fun y => B.indicator (paretoPDF 1 1) (c * y)) (hmeas.comp (measurable_const_mul c))]
  apply lintegral_mono
  intro y
  beta_reduce
  by_cases hy : c * y ∈ B
  · have hy' : y ∈ (fun y => c * y) ⁻¹' B := hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    by_cases h1 : 1 ≤ c * y
    · have hy1 : 1 ≤ y := by nlinarith
      have hypos : 0 < y := by linarith
      rw [paretoPDF_of_le h1, paretoPDF_of_le hy1, ← ENNReal.ofReal_mul hc0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      apply le_of_eq
      congr 1
      have : (-( (1:ℝ) + 1)) = ((-2 : ℤ) : ℝ) := by norm_num
      rw [this, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
      simp only [Real.one_rpow, mul_one, one_mul]
      field_simp
    · rw [paretoPDF_of_lt (not_le.mp h1)]; simp
  · rw [Set.indicator_of_notMem hy]; simp

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (hreg : SuperPareto.IsRegularSuperPareto P X)
    (t c : ℝ) (ht : 0 ≤ t) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    SuperPareto.invSurv P X (t / c) ≤ SuperPareto.invSurv P X t / c := by
  obtain ⟨f, hfm, hfc, -, hlaw, hf0, -⟩ := hreg
  have hfmeas : Measurable f := hfm.measurable
  have hS : ∀ s, P {ω | s < X ω} = paretoMeasure 1 1 (f ⁻¹' Set.Ioi s) := by
    intro s
    have h1 := Measure.map_apply hX (measurableSet_Ioi (a := s)) (μ := P)
    rw [hlaw, Measure.map_apply hfmeas measurableSet_Ioi] at h1
    exact h1.symm
  have hsub : (fun y => c * y) ⁻¹' (f ⁻¹' Set.Ioi t) ⊆ f ⁻¹' Set.Ioi (t / c) := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_Ioi] at hy ⊢
    have hconv := hfc.2 (Set.mem_univ y) (Set.mem_univ 0) hc0.le (sub_nonneg.mpr hc1)
      (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hf0] at hconv
    rw [div_lt_iff₀ hc0]
    nlinarith
  have hkey : ENNReal.ofReal c * P {ω | t < X ω} ≤ P {ω | t / c < X ω} := by
    rw [hS, hS]
    exact (superPareto_pareto_scale c hc0 hc1 _ (hfmeas measurableSet_Ioi)).trans
      (measure_mono hsub)
  have hkeyR : c * P.real {ω | t < X ω} ≤ P.real {ω | t / c < X ω} := by
    have := ENNReal.toReal_mono (measure_ne_top P _) hkey
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le] at this
  have hmono : P.real {ω | t / c < X ω} ≤ P.real {ω | t < X ω} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have : t ≤ t / c := by rw [le_div_iff₀ hc0]; nlinarith
    linarith
  unfold SuperPareto.invSurv
  set a := P.real {ω | t < X ω}
  set b := P.real {ω | t / c < X ω}
  have hb0 : 0 ≤ b := measureReal_nonneg
  rcases (measureReal_nonneg : 0 ≤ a).eq_or_lt with ha | ha
  · have ha0 : a = 0 := ha.symm
    have : b = 0 := le_antisymm (ha0 ▸ hmono) hb0
    simp [this, ha0]
  · have hbpos : 0 < b := lt_of_lt_of_le (mul_pos hc0 ha) hkeyR
    rw [div_div, div_le_div_iff₀ hbpos (mul_pos ha hc0)]
    linarith
