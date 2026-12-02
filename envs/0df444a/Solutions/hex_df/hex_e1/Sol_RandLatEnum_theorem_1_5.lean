-- Prove2me | solution 1 for RandLatEnum.theorem_1_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:13:37.70268+00:00
-- url     : https://prove2.me/submissions/e1ea39b6-a5eb-4b59-9100-f36bd921706b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_49.hex_e5.Def_KannanLattice_Core_Lattice
import Definitions.hex_40.hex_68.Def_RandLatEnum_X
import Definitions.hex_7d.hex_6e.Def_RandLatEnum_latticeOf
import Definitions.hex_c0.hex_86.Def_RandLatEnum_IsHaarLatticeMeasure
import Definitions.hex_1c.hex_92.Def_RandLatEnum_treeSize
import Definitions.hex_70.hex_88.Def_RandLatEnum_cFlat
import Theorems.hex_5c.hex_0f.Thm_RandLatEnum_eq_7_6
import Theorems.hex_be.hex_fb.Thm_RandLatEnum_proposition_3_1

section
namespace RandLatEnum

open MeasureTheory Filter Topology KannanLattice.Core

theorem chk_theorem_1_5 (μ : ∀ n : ℕ, Measure (X n)) (hμ : ∀ n, IsHaarLatticeMeasure (μ n)) :
    ∃ g : ℕ → ℝ, Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => μ n {x : X n | ∃ B : Module.Basis (Fin n) ℤ (latticeOf x),
          (treeSize (fun i => (B i : EuclideanSpace ℝ (Fin n)))
              (lambdaOne (latticeOf x : Set (EuclideanSpace ℝ (Fin n)))) : ℝ) <
            (n : ℝ) ^ (cFlat * n + g n)}) atTop (𝓝 0) := by
  obtain ⟨g1, hg1, hT1⟩ := RandLatEnum.eq_7_6 μ hμ
  obtain ⟨C, hC, κ, hκ, hP⟩ := RandLatEnum.proposition_3_1 μ hμ
  refine ⟨fun n => -(g1 n) * n - C * n / Real.log n, ?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => C / Real.log n) atTop (𝓝 0) := h1.const_div_atTop C
    have h3 := (hg1.neg).sub h2
    simp only [neg_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  · have hup : Tendsto (fun n : ℕ => μ n {x : X n | ∃ B : Module.Basis (Fin n) ℤ (latticeOf x),
          maxPrefixLogDet (fun i => (B i : EuclideanSpace ℝ (Fin n))) <
            (cFlat - g1 n) * n * Real.log n} +
        ENNReal.ofReal (Real.exp (-κ * n))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-κ * n))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have : Tendsto (fun n : ℕ => -κ * (n : ℝ)) atTop atBot :=
          tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
        exact Real.tendsto_exp_atBot.comp this
      simpa using hT1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => zero_le) ?_
    filter_upwards [hP, eventually_ge_atTop 2] with n hPn hn2
    refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _) (add_le_add le_rfl hPn))
    intro x hx
    obtain ⟨B, hB⟩ := hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_not] at hnot
    obtain ⟨h76, h31⟩ := hnot
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hn0 : (0 : ℝ) < n := by positivity
    obtain ⟨hT, -⟩ := h31 B
    have hT0 : (0 : ℝ) < (treeSize (fun i => (B i : EuclideanSpace ℝ (Fin n)))
              (lambdaOne (latticeOf x : Set (EuclideanSpace ℝ (Fin n)))) : ℝ) := by
      unfold treeSize; positivity
    have := Real.log_lt_log hT0 hB
    rw [Real.log_rpow hn0] at this
    have hm := h76 B
    have h4 := (abs_le.mp hT).1
    have e : (cFlat * n + (-(g1 n) * n - C * n / Real.log n)) * Real.log n =
        (cFlat - g1 n) * n * Real.log n - C * n := by
      field_simp; ring
    rw [e] at this
    linarith
end RandLatEnum
end

theorem solution : type_of% @RandLatEnum.chk_theorem_1_5 := @RandLatEnum.chk_theorem_1_5
