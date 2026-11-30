-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.geo_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:27:38.215902+00:00
-- url     : https://prove2.me/submissions/80e4d0bd-0a49-4d5d-82e5-bc2f8a6275fa

import Mathlib
import Definitions.hex_78.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GeomQuarter
import Theorems.hex_30.hex_2f.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_GeometricWindowBounds_geo_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
theorem _root_.solution (T : Finset ℤ) {x0 B : ℝ} (hx0 : 0 < x0) (hB : 0 ≤ B) (f : ℤ → ℝ)
    (hf : ∀ n ∈ T, |f n| ≤ B * ((4 : ℝ) ^ n)⁻¹) (hz : ∀ n ∈ T, f n ≠ 0 → x0 < (4 : ℝ) ^ n) :
    |∑ n ∈ T, f n| ≤ 4 / 3 * B / x0 := by
  rw [← Finset.sum_filter_of_ne hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ n ∈ T.filter (fun n => x0 < (4 : ℝ) ^ n), |f n| ≤ B * ((4 : ℝ) ^ n)⁻¹ :=
    fun n hn => hf n (Finset.mem_filter.1 hn).1
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  rcases (T.filter (fun n => x0 < (4 : ℝ) ^ n)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, mul_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hB) hx0.le
  · have hmin := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have h1 := geo_sum (T.filter (fun n => x0 < (4 : ℝ) ^ n)) (Finset.min' _ hne)
      fun n hn => Finset.min'_le _ n hn
    have h2 : ((4 : ℝ) ^ Finset.min' _ hne)⁻¹ ≤ x0⁻¹ := inv_anti₀ hx0 hmin.le
    calc B * ∑ n ∈ T.filter (fun n => x0 < (4 : ℝ) ^ n), ((4 : ℝ) ^ n)⁻¹ ≤ B * (4 / 3 * x0⁻¹) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) hB
      _ = 4 / 3 * B / x0 := by ring
end PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
