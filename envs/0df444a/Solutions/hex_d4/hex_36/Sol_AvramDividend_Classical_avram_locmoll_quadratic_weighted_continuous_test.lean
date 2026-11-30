-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_quadratic_weighted_continuous_test
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:02:18.533226+00:00
-- url     : https://prove2.me/submissions/b96ddeb2-64be-4074-8305-bc7e30985964

import Mathlib
import Theorems.hex_e7.hex_09.Thm_AvramDividend_Classical_avram_locmoll_quadratic_source_integrable
import Theorems.hex_61.hex_a7.Thm_AvramDividend_Classical_avram_locmoll_quadratic_jump_integrable
import Theorems.hex_4a.hex_3d.Thm_AvramDividend_Classical_avram_locmoll_quadratic_weighted_smalltime
import Theorems.hex_32.hex_1e.Thm_AvramDividend_Classical_avram_locmoll_bounded_continuous_moment_test
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Identify the quadratic weighted limit from its polynomial moments. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (H : ℝ → ℝ) (hH : Continuous H)
    (M : ℝ) (hM : ∀ z, 0 ≤ z → |H z| ≤ M) :
    Tendsto (fun h : ℝ => (∫ ω, (Real.exp (X.X h.toNNReal ω)-1)^2 *
      H (Real.exp (X.X h.toNNReal ω)) ∂P) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 * H 1 +
        ∫ y in Iio (0 : ℝ), (Real.exp y-1)^2 * H (Real.exp y) ∂X.ν)) := by
  classical
  let V (h : ℝ) : Ω → ℝ := fun ω => Real.exp (X.X h.toNNReal ω)
  let a (h : ℝ) : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((V h ω-1)^2)
  let b : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((Real.exp y-1)^2)
  let N : Measure ℝ := ((X.ν.restrict (Iio 0)).withDensity b).map Real.exp
  let B : Measure ℝ := ENNReal.ofReal (X.σ^2) • Measure.dirac 1
  let μ : Measure ℝ := B + N
  let μi (h : ℝ) : Measure ℝ := if 0 < h then
    (ENNReal.ofReal h)⁻¹ • ((P.withDensity (a h)).map (V h)) else 0
  have hV (h : ℝ) : Measurable (V h) :=
    Real.measurable_exp.comp ((X.adapted _).mono (𝓕.le _) le_rfl)
  have ha (h : ℝ) : Measurable (a h) :=
    ((hV h).sub_const 1 |>.pow_const 2).ennreal_ofReal
  have hb : Measurable b := by fun_prop
  have haR (h : ℝ) (ω : Ω) : (a h ω).toReal = (V h ω-1)^2 :=
    ENNReal.toReal_ofReal (sq_nonneg _)
  have hbR (y : ℝ) : (b y).toReal = (Real.exp y-1)^2 :=
    ENNReal.toReal_ofReal (sq_nonneg _)
  have hmi (h : ℝ) (k : ℕ) :
      Integrable (fun z : ℝ => z^k) ((P.withDensity (a h)).map (V h)) := by
    apply (integrable_map_measure (by fun_prop) (hV h).aemeasurable).2
    apply (integrable_withDensity_iff_integrable_smul' (ha h)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
    have hh := avram_locmoll_quadratic_source_integrable X h.toNNReal (k : ℝ)
      (Nat.cast_nonneg k)
    simpa [Function.comp_def,haR,smul_eq_mul,V,Real.exp_nat_mul,mul_comm] using hh
  have hmN (k : ℕ) : Integrable (fun z : ℝ => z^k) N := by
    apply (integrable_map_measure (by fun_prop) Real.measurable_exp.aemeasurable).2
    apply (integrable_withDensity_iff_integrable_smul' hb
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
    have hh := avram_locmoll_quadratic_jump_integrable X (k : ℝ) (Nat.cast_nonneg k)
    refine hh.congr (Eventually.of_forall ?_)
    intro y
    change Real.exp ((k : ℝ)*y)*(Real.exp y-1)^2 =
      (b y).toReal • (Real.exp y)^k
    rw [hbR,Real.exp_nat_mul,smul_eq_mul]
    ring
  have hmB (k : ℕ) : Integrable (fun z : ℝ => z^k) B :=
    (integrable_dirac (a := (1 : ℝ)) (f := fun z : ℝ => z^k)
      (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hpowi (h : ℝ) (k : ℕ) : Integrable (fun z : ℝ => z^k) (μi h) := by
    by_cases hh : 0 < h
    · simp only [μi,if_pos hh]
      exact (hmi h k).smul_measure (by simp [hh])
    · simp [μi,hh]
  have hpow (k : ℕ) : Integrable (fun z : ℝ => z^k) μ :=
    (hmB k).add_measure (hmN k)
  have hpositive (h : ℝ) : ∀ᵐ z ∂μi h, 0 ≤ z := by
    by_cases hh : 0 < h
    · simp only [μi,if_pos hh]
      apply Measure.ae_smul_measure
      rw [ae_map_iff (hV h).aemeasurable measurableSet_Ici]
      exact Eventually.of_forall (fun ω => (Real.exp_pos _).le)
    · simp [μi,hh]
  have hNsupp : ∀ᵐ z ∂N, z ∈ Icc (0 : ℝ) 1 := by
    dsimp only [N]
    apply (ae_map_iff (p := fun z : ℝ => z ∈ Icc (0 : ℝ) 1)
      Real.measurable_exp.aemeasurable measurableSet_Icc).2
    apply (ae_withDensity_iff hb).2
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy _
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (le_of_lt hy)⟩
  have hBsupp : ∀ᵐ z ∂B, z ∈ Icc (0 : ℝ) 1 := by
    apply Measure.ae_smul_measure
    simp [ae_dirac_eq]
  have hsupp : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1 :=
    ae_add_measure_iff.mpr ⟨hBsupp,hNsupp⟩
  have hsource (h : ℝ) (hh : 0 < h) (J : ℝ → ℝ) (hJ : Measurable J) :
      (∫ z, J z ∂μi h) = (∫ ω, (V h ω-1)^2*J (V h ω) ∂P)/h := by
    simp only [μi,if_pos hh]
    rw [integral_smul_measure,
      integral_map_of_stronglyMeasurable (hV h) hJ.stronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (ha h)
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp [haR,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hh.le,div_eq_mul_inv,mul_comm]
  have hjump (J : ℝ → ℝ) (hJ : Measurable J) :
      (∫ z, J z ∂N) = ∫ y in Iio (0 : ℝ), (Real.exp y-1)^2*J (Real.exp y) ∂X.ν := by
    dsimp only [N]
    rw [integral_map_of_stronglyMeasurable Real.measurable_exp hJ.stronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hb
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [hbR,smul_eq_mul]
  have hgauss (J : ℝ → ℝ) :
      (∫ z, J z ∂B) = X.σ^2*J 1 := by
    simp [B,ENNReal.toReal_ofReal (sq_nonneg X.σ),smul_eq_mul]
  have hmom (k : ℕ) : Tendsto (fun h => ∫ z : ℝ, z^k ∂μi h)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z : ℝ, z^k ∂μ)) := by
    rw [show μ = B+N from rfl,integral_add_measure (hmB k) (hmN k),
      hgauss (fun z : ℝ => z^k),hjump (fun z : ℝ => z^k) (by fun_prop)]
    have hh := avram_locmoll_quadratic_weighted_smalltime X (k : ℝ) 1
      (Nat.cast_nonneg k) zero_le_one
    simp only [one_mul,one_pow,mul_one,Real.exp_nat_mul] at hh ⊢
    simp_rw [mul_comm (Real.exp _ ^ k) ((Real.exp _ - 1)^2)] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with h hhpos
    rw [hsource h hhpos (fun z : ℝ => z^k) (by fun_prop)]
  have hi (h : ℝ) : Integrable H (μi h) := by
    have hh := (hpowi h 0).const_mul M
    refine hh.mono' hH.measurable.aestronglyMeasurable ?_
    filter_upwards [hpositive h] with z hz
    simpa [Real.norm_eq_abs] using hM z hz
  have hI : Integrable H μ := by
    have hh := (hpow 0).const_mul M
    refine hh.mono' hH.measurable.aestronglyMeasurable ?_
    filter_upwards [hsupp] with z hz
    simpa [Real.norm_eq_abs] using hM z hz.1
  have hlim := avram_locmoll_bounded_continuous_moment_test (𝓝[>] (0 : ℝ)) μi μ
    hpositive hsupp hpowi hpow hmom H hH.continuousOn M hM hi hI
  obtain ⟨hIB,hIN⟩ := integrable_add_measure.mp (show Integrable H (B+N) from hI)
  rw [show μ = B+N from rfl,integral_add_measure hIB hIN,hgauss H,hjump H hH.measurable] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact hsource h hh H hH.measurable
