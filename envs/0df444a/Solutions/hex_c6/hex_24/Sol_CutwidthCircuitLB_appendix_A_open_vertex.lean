-- Prove2me | solution 1 for CutwidthCircuitLB.appendix_A_open_vertex
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:54:42.997163+00:00
-- url     : https://prove2.me/submissions/1b720332-f2ef-442e-beb0-7d1615b91b46

import Mathlib
import Definitions.hex_06.hex_5c.Def_CutwidthCircuitLB_Separates
import Definitions.hex_49.hex_71.Def_CutwidthCircuitLB_IsOpenAt
import Theorems.hex_19.hex_2f.Thm_CutwidthCircuitLB_appendix_A_sheppard
open MeasureTheory ProbabilityTheory

namespace CutwidthCircuitLB.Dev47

open Classical in
lemma open_eq (t a b c : ℝ) (ha : a ≠ t) (hb : b ≠ t) (hc : c ≠ t) :
    (if IsOpenAt t a b c then (1 : ℝ) else 0) =
      1 / 2 * ((if Separates t a b then (1 : ℝ) else 0) + (if Separates t a c then (1 : ℝ) else 0)
        + (if Separates t b c then (1 : ℝ) else 0)) := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2 <;>
    rcases lt_or_gt_of_ne hc with h3 | h3 <;>
    simp [IsOpenAt, Separates, min_lt_iff, lt_max_iff, h1, h2, h3, h1.le, h2.le, h3.le,
      not_lt.2 h1.le, not_lt.2 h2.le, not_lt.2 h3.le] <;> norm_num

lemma null_level (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ = 1) (t : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {ω | inner ℝ y ω = t} = 0 := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ y with hL
  have hLn : ‖L‖ = 1 := by rw [hL, innerSL_apply_norm]; exact hy
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) L
  rw [variance_dual_stdGaussian, hLn] at hmap
  have hpre : {ω | inner ℝ y ω = t} = L ⁻¹' {t} := by
    ext ω; simp [hL]
  rw [hpre, ← Measure.map_apply L.continuous.measurable (measurableSet_singleton t), hmap]
  have hv : ((1 : ℝ) ^ 2).toNNReal ≠ 0 := by simp
  rw [gaussianReal_of_var_ne_zero _ hv]
  rw [withDensity_apply _ (measurableSet_singleton t)]
  simp

lemma meas_sep (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MeasurableSet {ω : EuclideanSpace ℝ (Fin d) | Separates t (inner ℝ u ω) (inner ℝ v ω)} := by
  unfold Separates
  rw [Set.setOf_and]
  refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop

lemma meas_open (d : ℕ) (u v w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MeasurableSet {ω : EuclideanSpace ℝ (Fin d) |
      IsOpenAt t (inner ℝ u ω) (inner ℝ v ω) (inner ℝ w ω)} := by
  unfold IsOpenAt
  rw [Set.setOf_and]
  refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop

end CutwidthCircuitLB.Dev47

namespace CutwidthCircuitLB

theorem chk_appendix_A_open_vertex (d : ℕ) (y : Fin 3 → EuclideanSpace ℝ (Fin d))
    (hy : ∀ i, ‖y i‖ = 1) (t : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {ω | IsOpenAt t (inner ℝ (y 0) ω) (inner ℝ (y 1) ω) (inner ℝ (y 2) ω)} =
      1 / 2 * ((stdGaussian (EuclideanSpace ℝ (Fin d))).real
          {ω | Separates t (inner ℝ (y 0) ω) (inner ℝ (y 1) ω)} +
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          {ω | Separates t (inner ℝ (y 0) ω) (inner ℝ (y 2) ω)} +
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          {ω | Separates t (inner ℝ (y 1) ω) (inner ℝ (y 2) ω)}) ∧
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {ω | IsOpenAt t (inner ℝ (y 0) ω) (inner ℝ (y 1) ω) (inner ℝ (y 2) ω)} ≤
      1 / (2 * Real.pi) * (Real.arccos (inner ℝ (y 0) (y 1)) +
        Real.arccos (inner ℝ (y 0) (y 2)) + Real.arccos (inner ℝ (y 1) (y 2))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  have hae : ∀ᵐ ω ∂γ, ∀ i, inner ℝ (y i) ω ≠ t := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa using Dev47.null_level d (y i) (hy i) t
  have h1 : γ.real {ω | IsOpenAt t (inner ℝ (y 0) ω) (inner ℝ (y 1) ω) (inner ℝ (y 2) ω)} =
      1 / 2 * (γ.real {ω | Separates t (inner ℝ (y 0) ω) (inner ℝ (y 1) ω)} +
        γ.real {ω | Separates t (inner ℝ (y 0) ω) (inner ℝ (y 2) ω)} +
        γ.real {ω | Separates t (inner ℝ (y 1) ω) (inner ℝ (y 2) ω)}) := by
    have m01 := Dev47.meas_sep d (y 0) (y 1) t
    have m02 := Dev47.meas_sep d (y 0) (y 2) t
    have m12 := Dev47.meas_sep d (y 1) (y 2) t
    have mo := Dev47.meas_open d (y 0) (y 1) (y 2) t
    rw [← integral_indicator_one mo, ← integral_indicator_one m01, ← integral_indicator_one m02,
      ← integral_indicator_one m12]
    have i01 : Integrable ({ω | Separates t (inner ℝ (y 0) ω) (inner ℝ (y 1) ω)}.indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ)) γ := (integrable_const (1 : ℝ)).indicator m01
    have i02 : Integrable ({ω | Separates t (inner ℝ (y 0) ω) (inner ℝ (y 2) ω)}.indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ)) γ := (integrable_const (1 : ℝ)).indicator m02
    have i12 : Integrable ({ω | Separates t (inner ℝ (y 1) ω) (inner ℝ (y 2) ω)}.indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ)) γ := (integrable_const (1 : ℝ)).indicator m12
    have i012 : Integrable (fun a => {ω | Separates t (inner ℝ (y 0) ω) (inner ℝ (y 1) ω)}.indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ) a + {ω | Separates t (inner ℝ (y 0) ω)
          (inner ℝ (y 2) ω)}.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) a) γ := i01.add i02
    rw [← integral_add i01 i02, ← integral_add i012 i12, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have := Dev47.open_eq t _ _ _ (hω 0) (hω 1) (hω 2)
    classical
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    convert this using 2
  refine ⟨h1, ?_⟩
  rw [h1]
  have s01 := appendix_A_sheppard d (y 0) (y 1) (hy 0) (hy 1)
  have s02 := appendix_A_sheppard d (y 0) (y 2) (hy 0) (hy 2)
  have s12 := appendix_A_sheppard d (y 1) (y 2) (hy 1) (hy 2)
  have a := s01.2 t
  have b := s02.2 t
  have c := s12.2 t
  rw [s01.1] at a
  rw [s02.1] at b
  rw [s12.1] at c
  have hpi := Real.pi_pos
  have : 1 / (2 * Real.pi) * (Real.arccos (inner ℝ (y 0) (y 1)) +
        Real.arccos (inner ℝ (y 0) (y 2)) + Real.arccos (inner ℝ (y 1) (y 2))) =
      1 / 2 * (Real.arccos (inner ℝ (y 0) (y 1)) / Real.pi +
        Real.arccos (inner ℝ (y 0) (y 2)) / Real.pi + Real.arccos (inner ℝ (y 1) (y 2)) / Real.pi) := by
    field_simp
  rw [this]
  linarith

end CutwidthCircuitLB

theorem solution : type_of% @CutwidthCircuitLB.chk_appendix_A_open_vertex := @CutwidthCircuitLB.chk_appendix_A_open_vertex

