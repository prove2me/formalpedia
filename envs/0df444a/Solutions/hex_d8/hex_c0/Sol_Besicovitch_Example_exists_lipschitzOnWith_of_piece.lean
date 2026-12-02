-- Prove2me | solution 1 for Besicovitch.Example.exists_lipschitzOnWith_of_piece
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:12.717197+00:00
-- url     : https://prove2.me/submissions/9533ddab-4ed1-4c15-84f1-c4ecf69d4c2f

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_76.hex_7d.Thm_Besicovitch_Example_mem_besicovitchSet_iff
public import Theorems.hex_d4.hex_84.Thm_Besicovitch_Example_lipschitzWith_curve_coord
public import Theorems.hex_01.hex_94.Thm_Besicovitch_Example_hausdorffMeasure_image_le_volume_image
public import Theorems.hex_7a.hex_4c.Thm_Besicovitch_Example_clm_abs_apply_one_pos
public import Theorems.hex_0f.hex_bb.Thm_Besicovitch_Example_abs_sub_le_of_approximatesLinearOn

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {K : ℝ≥0} {f : ℝ → Plane} (hf : LipschitzWith K f)
    {P : Set ℝ} (hP : P ⊆ f ⁻¹' besicovitchSet) {A : ℝ →L[ℝ] ℝ} (hA : A ≠ 0)
    (happ : ApproximatesLinearOn (fun t ↦ f t 0) A P (‖A‖₊ / 2))
    (hpos : 0 < μH[1] (f '' P)) :
    ∃ (L : ℝ≥0) (S : Set ℝ), S ⊆ Icc 0 1 ∧ 0 < volume S ∧
      LipschitzOnWith L besicovitchFun S := by
  set a := |A 1|
  have ha : 0 < a := clm_abs_apply_one_pos hA
  refine ⟨⟨2 * K / a, by positivity⟩, (fun t ↦ f t 0) '' P, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (mem_besicovitchSet_iff.mp (hP ht)).1
  · by_contra h
    rw [not_lt, nonpos_iff_eq_zero] at h
    have := hausdorffMeasure_image_le_volume_image hP
    rw [h, mul_zero] at this
    exact absurd (hpos.trans_le this) (lt_irrefl _)
  · refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    show |besicovitchFun (f s 0) - besicovitchFun (f s' 0)| ≤ 2 * K / a * |f s 0 - f s' 0|
    rw [← (mem_besicovitchSet_iff.mp (hP hs)).2, ← (mem_besicovitchSet_iff.mp (hP hs')).2]
    have hK := (lipschitzWith_curve_coord hf 1).dist_le_mul s s'
    rw [Real.dist_eq, Real.dist_eq] at hK
    have hl := abs_sub_le_of_approximatesLinearOn happ hs hs'
    calc |f s 1 - f s' 1| ≤ K * |s - s'| := hK
      _ = 2 * K / a * (a / 2 * |s - s'|) := by field_simp
      _ ≤ 2 * K / a * |f s 0 - f s' 0| := by gcongr
end Besicovitch.Example
