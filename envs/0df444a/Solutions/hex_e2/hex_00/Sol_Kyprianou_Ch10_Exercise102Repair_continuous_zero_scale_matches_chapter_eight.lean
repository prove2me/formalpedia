-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.continuous_zero_scale_matches_chapter_eight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:47:15.380075+00:00
-- url     : https://prove2.me/submissions/f530f818-1fd4-43a2-9544-feeea0b8fa02

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)


theorem solution
    (T : Mechanism.Parameters) (ψ V : ℝ → ℝ)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ))
    (hPhi : Phi ψ 0 = 0) (hPos : ∀ θ : ℝ, 0 < θ → 0 < ψ θ)
    (hV : IsQScale ψ 0 V) (W : Time → ℝ) (hW : IsZeroScaleFunction T W)
    (hCont : Continuous W) :
    ∀ y : ℝ, 0 ≤ y → V y = W (Real.toNNReal y) := by
  let w := fun y : ℝ => W (Real.toNNReal y)
  have hw : Continuous w := hCont.comp continuous_real_toNNReal
  have hEq : ∀ y : ℝ, 0 < y → V y = w y := by
    apply AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq V w 0
      (hV.2.2.2.1.mono Ioi_subset_Ici_self) hw.continuousOn
      (fun y _ => hV.2.2.1 y) (fun y _ => hW.1 _)
    intro θ hθ
    have hVI := hV.2.2.2.2.2 θ hθ.le (by rwa [hPhi])
    let f := fun y : ℝ => Real.exp (-θ*y) * w y
    have hf : Measurable f := Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id) |>.mul hw.measurable
    have hnon : ∀ y : ℝ, 0 ≤ f y := fun y => mul_nonneg (Real.exp_nonneg _) (hW.1 _)
    have hL : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y)) =
        ENNReal.ofReal (1 / ψ θ) := by
      have H := hW.2 (Real.toNNReal θ) (by rw [← hψ θ hθ.le]; exact hPos θ hθ)
      simp only [Real.coe_toNNReal θ hθ.le, ← hψ θ hθ.le] at H
      rw [← H]
      apply lintegral_congr
      intro y
      simp only [f, w, ENNReal.ofReal_mul (Real.exp_nonneg _), neg_mul]
    have hI : IntegrableOn f (Ioi (0 : ℝ)) := by
      apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
        (Eventually.of_forall hnon)).1
      rw [hL]
      exact ENNReal.ofReal_ne_top
    refine ⟨hVI.1, hI, ?_⟩
    rw [hVI.2, sub_zero, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnon)
      hf.aestronglyMeasurable, hL,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one (hPos θ hθ).le), one_div]
  intro y hy
  rcases eq_or_lt_of_le hy with h|h
  · subst y
    have hev : ∀ᶠ y : ℝ in nhdsWithin 0 (Ioi 0), y ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hV.2.2.2.1 0 (by simp)).mono Ioi_subset_Ici_self)
      hw.continuousAt.continuousWithinAt
      (hev.mono hEq)
  · exact hEq y h
