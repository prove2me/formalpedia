-- Prove2me | solution 1 for Auto.aux_secondGaussian_openTail_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:17:05.906148+00:00
-- url     : https://prove2.me/submissions/79db9753-dd0e-4c1e-9550-b4653fa9205e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Integrable (fun x : ℝ => if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0) := by
  let f : ℝ → ℝ := fun r => if (1 / 2 : ℝ) < r then r ^ (-2 : ℝ) else 0
  have hpos : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi (1 / 2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hf : Integrable f := by
    rw [show f = (Set.Ioi (1 / 2 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) by
      funext x
      simp only [f, Set.indicator_apply, Set.mem_Ioi]]
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hpos
  have hfneg : Integrable (fun x : ℝ => f (-x)) := by
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hf
  have hrewrite : (fun x : ℝ => if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0) =
      fun x : ℝ => f x + f (-x) := by
    funext x
    simp only [f]
    by_cases hpos : (1 / 2 : ℝ) < x
    · have habs : |x| = x := abs_of_pos (by linarith)
      rw [habs]
      have hneg : ¬ (1 / 2 : ℝ) < -x := by linarith
      rw [if_pos hpos, if_neg hneg, add_zero]
    · by_cases hneg : (1 / 2 : ℝ) < -x
      · have habs : |x| = -x := abs_of_neg (by linarith)
        rw [habs]
        rw [if_pos hneg, if_neg hpos, zero_add]
      · have habs : |x| ≤ (1 / 2 : ℝ) := by
          rw [abs_le]
          constructor <;> linarith
        rw [if_neg (not_lt.mpr habs), if_neg hpos, if_neg hneg]
        norm_num
  rw [hrewrite]
  exact hf.add (by simpa [Function.comp_def] using hfneg)
end Auto
