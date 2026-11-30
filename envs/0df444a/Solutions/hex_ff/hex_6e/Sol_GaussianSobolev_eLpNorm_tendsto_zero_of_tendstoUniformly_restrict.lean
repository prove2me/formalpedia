-- Prove2me | solution 1 for GaussianSobolev.eLpNorm_tendsto_zero_of_tendstoUniformly_restrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:27.449054+00:00
-- url     : https://prove2.me/submissions/0e65c993-8047-43b2-a5ab-7211af3f06ef

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {f : ℕ → E n → ℝ} {g : E n → ℝ}
    {s : Set (E n)} (hμ : volume s < ⊤)
    (hf_zero : ∀ i x, x ∉ s → f i x = 0) (hg_zero : ∀ x, x ∉ s → g x = 0)
    (h_unif : TendstoUniformly f g Filter.atTop) :
    Filter.Tendsto (fun i => eLpNorm (f i - g) 2 volume) Filter.atTop (nhds 0) := by
  have h_restrict : ∀ i, eLpNorm (f i - g) 2 volume = eLpNorm (f i - g) 2 (volume.restrict s) := by
    intro i
    symm
    apply eLpNorm_restrict_eq_of_support_subset
    intro x hx
    rw [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hx
    by_contra hxs
    simp_all
  simp_rw [h_restrict]
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at h_unif
  by_cases hμ_zero : volume s = 0
  · use 0
    intro i _
    rw [Measure.restrict_zero_set hμ_zero, eLpNorm_measure_zero]
    exact zero_le
  · by_cases hε_top : ε = ⊤
    · use 0; intro i _; rw [hε_top]; exact le_top
    have h_sqrt_pos : 0 < (volume s).toReal.sqrt :=
      Real.sqrt_pos.mpr (ENNReal.toReal_pos hμ_zero hμ.ne)
    set δ := ε.toReal / (2 * (volume s).toReal.sqrt) with hδ_def
    have hδ_pos : 0 < δ := by
      apply div_pos
      · exact ENNReal.toReal_pos hε.ne' hε_top
      · linarith [h_sqrt_pos]
    have hN := h_unif δ hδ_pos
    simp only [Filter.eventually_atTop] at hN
    obtain ⟨N, hN⟩ := hN
    use N
    intro i hi
    have h_bound : eLpNorm (f i - g) 2 (volume.restrict s) ≤ ENNReal.ofReal δ * (volume s) ^ (1/2 : ℝ) := by
      calc eLpNorm (f i - g) 2 (volume.restrict s)
          ≤ eLpNorm (fun _ => δ) 2 (volume.restrict s) := by
            apply eLpNorm_mono_ae
            rw [Filter.eventually_iff_exists_mem]
            use Set.univ
            constructor
            · exact Filter.univ_mem
            · intro x _
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ_pos]
              specialize hN i hi x
              rw [dist_eq_norm, Real.norm_eq_abs] at hN
              rw [Pi.sub_apply, abs_sub_comm]
              exact le_of_lt hN
        _ = ENNReal.ofReal |δ| * (volume.restrict s Set.univ) ^ (1/2 : ℝ) := by
            rw [eLpNorm_const]
            · congr 1
              · rw [Real.enorm_eq_ofReal_abs]
            · norm_num
            · intro h
              rw [Measure.restrict_eq_zero] at h
              exact hμ_zero h
        _ = ENNReal.ofReal δ * (volume s) ^ (1/2 : ℝ) := by
            rw [abs_of_pos hδ_pos, Measure.restrict_apply_univ]
    calc eLpNorm (f i - g) 2 (volume.restrict s)
        ≤ ENNReal.ofReal δ * (volume s) ^ (1/2 : ℝ) := h_bound
      _ = ENNReal.ofReal (ε.toReal / (2 * (volume s).toReal.sqrt)) * (volume s) ^ (1/2 : ℝ) := by
          rw [hδ_def]
      _ ≤ ε := by
          have h_sqrt : (volume s) ^ (1/2 : ℝ) = ENNReal.ofReal ((volume s).toReal.sqrt) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hμ.ne]
            rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (1:ℝ)/2 ≥ 0)]
            rw [Real.sqrt_eq_rpow]
          rw [h_sqrt]
          have hε_nonneg : 0 ≤ ε.toReal / (2 * (volume s).toReal.sqrt) := by
            apply div_nonneg ENNReal.toReal_nonneg
            linarith [h_sqrt_pos]
          rw [← ENNReal.ofReal_mul hε_nonneg]
          have h_simp : ε.toReal / (2 * (volume s).toReal.sqrt) * (volume s).toReal.sqrt = ε.toReal / 2 := by
            field_simp
          rw [h_simp]
          calc ENNReal.ofReal (ε.toReal / 2)
              ≤ ENNReal.ofReal ε.toReal := by
                  apply ENNReal.ofReal_le_ofReal
                  linarith [ENNReal.toReal_nonneg (a := ε)]
            _ ≤ ε := ENNReal.ofReal_toReal_le
end GaussianSobolev
