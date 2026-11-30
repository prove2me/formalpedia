-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.regMax_dominated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:56.729947+00:00
-- url     : https://prove2.me/submissions/660184b8-9c9c-444a-9ea1-04f21888273f

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
private theorem kθ_eq_zero_of_half_le_abs {x : ℝ} (hx : 1 / 2 ≤ |x|) : ReciprocityTheory.AnForm.A.kθ x = 0 := by
  unfold ReciprocityTheory.AnForm.A.kθ
  by_contra hne
  have hm : x ∈ Function.support
      ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume) := hne
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
  exact absurd hm (not_lt.mpr hx)
private theorem tmax_eq_of_eqOn_of_le_at_mem {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) (I : Finset ι) (k₀ : ι)
    (hk₀ : k₀ ∈ I) (hI : ∀ j ∈ I, f j = g j) (hf : ∀ j ∉ I, f j ≤ f k₀) (hg : ∀ j ∉ I, g j ≤ g k₀) :
    ReciprocityTheory.AnForm.A.tmax f = ReciprocityTheory.AnForm.A.tmax g := by
  unfold ReciprocityTheory.AnForm.A.tmax
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    by_cases hj : j ∈ I
    · rw [hI j hj]
      exact Finset.le_sup' g (Finset.mem_univ j)
    · calc f j ≤ f k₀ := hf j hj
        _ = g k₀ := hI k₀ hk₀
        _ ≤ _ := Finset.le_sup' g (Finset.mem_univ k₀)
  · apply Finset.sup'_le
    intro j _
    by_cases hj : j ∈ I
    · rw [← hI j hj]
      exact Finset.le_sup' f (Finset.mem_univ j)
    · calc g j ≤ g k₀ := hg j hj
        _ = f k₀ := (hI k₀ hk₀).symm
        _ ≤ _ := Finset.le_sup' f (Finset.mem_univ k₀)
section Glue
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end Glue
end
end ReciprocityTheory.AnForm.P
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : RegMaxDominatedStatement := by
  intro ι _ _ _ η t k₀ I hη hk₀ hI
  unfold ReciprocityTheory.AnForm.A.regMax
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  by_cases hs : ∀ j, |h j| < 1 / 2
  · congr 1
    apply tmax_eq_of_eqOn_of_le_at_mem _ _ I k₀ hk₀
    · intro j hj
      simp [hj]
    · intro j hj
      show t j + η * h j ≤ t k₀ + η * h k₀
      have a := mul_lt_mul_of_pos_left (abs_lt.mp (hs j)).2 hη
      have b := mul_lt_mul_of_pos_left (abs_lt.mp (hs k₀)).1 hη
      have c := hI j hj
      linarith
    · intro j hj
      show (if j ∈ I then t j else t k₀ - η) + η * h j ≤ (if k₀ ∈ I then t k₀ else t k₀ - η) + η * h k₀
      rw [if_neg hj, if_pos hk₀]
      have a := mul_lt_mul_of_pos_left (abs_lt.mp (hs j)).2 hη
      have b := mul_lt_mul_of_pos_left (abs_lt.mp (hs k₀)).1 hη
      linarith
  · push_neg at hs
    obtain ⟨j, hj⟩ := hs
    have h0 : ∏ i, ReciprocityTheory.AnForm.A.kθ (h i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (kθ_eq_zero_of_half_le_abs hj)
    rw [h0, mul_zero, mul_zero]
end ReciprocityTheory.AnForm.P
