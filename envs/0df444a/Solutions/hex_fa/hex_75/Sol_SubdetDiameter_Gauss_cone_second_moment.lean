-- Prove2me | solution 1 for SubdetDiameter.Gauss.cone_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:34.806947+00:00
-- url     : https://prove2.me/submissions/860082be-fb0e-45c5-a559-759b2e6396fd

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_csm
theorem real_step (n : ℕ) (g M : ℝ) (hg : 0 ≤ g) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 < t → t < 1 → g + (1 - t ^ 2) / 2 * M ≤ (t ^ n)⁻¹ * g) :
    M ≤ n * g := by
  have key : ∀ t : ℝ, 0 < t → t < 1 →
      t ^ n * ((1 + t) / 2) * M ≤ (∑ i ∈ Finset.range n, t ^ i) * g := by
    intro t ht0 ht1
    have h1 := h t ht0 ht1
    have htn : 0 < t ^ n := pow_pos ht0 n
    have h2 : t ^ n * (g + (1 - t ^ 2) / 2 * M) ≤ g := by
      have := mul_le_mul_of_nonneg_left h1 htn.le
      rwa [← mul_assoc, mul_inv_cancel₀ htn.ne', one_mul] at this
    have hgeom := geom_sum_mul t n
    have h3 : (1 - t) * (t ^ n * ((1 + t) / 2) * M) ≤ (1 - t) * ((∑ i ∈ Finset.range n, t ^ i) * g) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hl : Filter.Tendsto (fun t : ℝ => t ^ n * ((1 + t) / 2) * M) (nhdsWithin 1 (Set.Iio 1))
      (nhds (1 ^ n * ((1 + 1) / 2) * M)) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuous_pow n).mul (continuous_const.add continuous_id |>.div_const 2)).mul
      continuous_const |>.tendsto 1
  have hr : Filter.Tendsto (fun t : ℝ => (∑ i ∈ Finset.range n, t ^ i) * g)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((∑ i ∈ Finset.range n, (1:ℝ) ^ i) * g)) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuous_finsetSum _ fun i _ => continuous_pow i).mul continuous_const).tendsto 1
  have hev : ∀ᶠ t in nhdsWithin (1:ℝ) (Set.Iio 1),
      t ^ n * ((1 + t) / 2) * M ≤ (∑ i ∈ Finset.range n, t ^ i) * g := by
    have : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (1:ℝ) (Set.Iio 1) :=
      Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with t ht using key t ht.1 ht.2
  have := le_of_tendsto_of_tendsto hl hr hev
  simpa using this
end SubdetDiameter.Gauss.Aux_csm
open SubdetDiameter.Gauss.Aux_csm in
theorem solution (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (hC : MeasurableSet C) (hcone : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) :
    ∫⁻ x in C, ‖x‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (n : ENNReal) * stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  set φ : EuclideanSpace ℝ (Fin n) → ENNReal := fun x =>
    ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2)) with hφ
  have hφm : Measurable φ := by
    apply ENNReal.measurable_ofReal.comp; fun_prop
  have hγ : stdGaussian (EuclideanSpace ℝ (Fin n)) = volume.withDensity φ :=
    SubdetDiameter.Gauss.stdGaussian_density n
  rw [hγ, setLIntegral_withDensity_eq_setLIntegral_mul _ hφm (by fun_prop) hC,
    withDensity_apply _ hC]
  simp only [Pi.mul_apply]
  set M := ∫⁻ x in C, φ x * ‖x‖ₑ ^ 2 ∂volume with hMdef
  set g := ∫⁻ x in C, φ x ∂volume with hgdef
  have hscale : ∀ t : ℝ, 0 < t →
      ∫⁻ x in C, φ (t • x) ∂volume = ENNReal.ofReal ((t ^ n)⁻¹) * g := by
    intro t ht
    have hind : (fun x => C.indicator (fun y => φ (t • y)) x) =
        (fun x => C.indicator φ (t • x)) := by
      funext x
      by_cases hx : x ∈ C
      · have : t • x ∈ C := hcone x hx t ht
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem this]
      · have : t • x ∉ C := by
          intro h'
          apply hx
          have := hcone _ h' t⁻¹ (inv_pos.mpr ht)
          rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem this]
    rw [← lintegral_indicator hC, hind]
    have hmeas : Measurable (C.indicator φ) := hφm.indicator hC
    rw [show (∫⁻ x, C.indicator φ (t • x) ∂volume) =
        ∫⁻ y, C.indicator φ y ∂(Measure.map (t • ·) volume) from
      (lintegral_map hmeas (measurable_const_smul t)).symm]
    rw [Measure.map_addHaar_smul _ ht.ne', lintegral_smul_measure, lintegral_indicator hC,
      finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)]
    rfl
  have hpt : ∀ t : ℝ, 0 < t → t < 1 → ∀ x : EuclideanSpace ℝ (Fin n),
      φ x + ENNReal.ofReal ((1 - t ^ 2) / 2) * (φ x * ‖x‖ₑ ^ 2) ≤ φ (t • x) := by
    intro t ht0 ht1 x
    have hs : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith
    simp only [hφ]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have he : Real.exp (-(t * ‖x‖) ^ 2 / 2) =
        Real.exp (-‖x‖ ^ 2 / 2) * Real.exp ((1 - t ^ 2) / 2 * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    have h1 := Real.add_one_le_exp ((1 - t ^ 2) / 2 * ‖x‖ ^ 2)
    have hE : 0 ≤ Real.exp (-‖x‖ ^ 2 / 2) := (Real.exp_pos _).le
    have : 0 ≤ c * Real.exp (-‖x‖ ^ 2 / 2) := mul_nonneg hc0 hE
    nlinarith [mul_le_mul_of_nonneg_left h1 this]
  have hm2 : Measurable fun x : EuclideanSpace ℝ (Fin n) => φ x * ‖x‖ₑ ^ 2 :=
    hφm.mul (by fun_prop)
  have hineq : ∀ t : ℝ, 0 < t → t < 1 →
      g + ENNReal.ofReal ((1 - t ^ 2) / 2) * M ≤ ENNReal.ofReal ((t ^ n)⁻¹) * g := by
    intro t ht0 ht1
    rw [← hscale t ht0, hgdef, hMdef, ← lintegral_const_mul _ hm2,
      ← lintegral_add_left hφm]
    exact setLIntegral_mono (by
      exact (hφm.comp (measurable_const_smul t))) (fun x _ => hpt t ht0 ht1 x)
  have hgfin : g ≠ ⊤ := by
    have : g = volume.withDensity φ C := (withDensity_apply _ hC).symm
    rw [this, ← hγ]; exact measure_ne_top _ _
  have hMfin : M ≠ ⊤ := by
    intro hM
    have := hineq (1/2) (by norm_num) (by norm_num)
    rw [hM, ENNReal.mul_top (by simp; norm_num), add_top, top_le_iff] at this
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgfin this
  have hreal : M.toReal ≤ n * g.toReal := by
    apply real_step n g.toReal M.toReal ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    intro t ht0 ht1
    have h := hineq t ht0 ht1
    have h' := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr h
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by nlinarith),
      ENNReal.toReal_ofReal (by positivity)] at h'
    exact h'
  rw [← ENNReal.ofReal_toReal hMfin, ← ENNReal.ofReal_toReal hgfin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal
