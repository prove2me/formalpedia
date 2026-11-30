-- Prove2me | solution 1 for GlobalTheory.Mean4O.locallyIntegrableOn_of_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:40:00.437869+00:00
-- url     : https://prove2.me/submissions/aa7b4dbb-b916-4a09-ba47-6891efd4dd91

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_86.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundedLocallyIntegrable
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_2f.hex_8e.Thm_ReciprocityTheory_AnForm_M_locDensPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (Z : Set X)
    (r : X → ℝ) (Om : LocPot X) (h : IsBd A Z r Om) (u : X → ℝ) (C : ℝ) (hu : A.SmoothOn Zᶜ u)
    (hb : ∀ x, x ∉ Z → |u x| ≤ C * Real.log (r x)) (j : Fin A.n) :
    MeasureTheory.LocallyIntegrableOn (u ∘ (A.chart j).symm) (A.chart j).target MeasureTheory.volume := by
  obtain ⟨hZ, hnull, hpot, hpos, -, hr, -, hint, -⟩ := h
  have hD := locDensPos A (fun _ => Om) (fun _ => hpot) (fun _ => hpos) j
  have hDc := locDensCont A (fun _ => Om) (fun _ => hpot) j
  rw [locallyIntegrableOn_iff (A.chart j).open_target.isLocallyClosed]
  intro K hK hKc
  have hinv : ContinuousOn (fun y => |C| * (locDens A (fun _ => Om) j y)⁻¹) K :=
    continuousOn_const.mul ((hDc.mono hK).inv₀ fun y hy => (hD y (hK hy)).ne')
  have h1 := (hint j K hK hKc).mul_continuousOn hinv hKc
  have hVo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ) :=
    (A.chart j).isOpen_inter_preimage_symm hZ.isOpen_compl
  have hae : ∀ᵐ y ∂(volume : Measure (Fin e → ℂ)), y ∉ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Z :=
    measure_eq_zero_iff_ae_notMem.1 (hnull j)
  have hKV : K =ᵐ[volume] (K ∩ ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ) : Set _) := by
    filter_upwards [hae] with y hy
    refine propext ⟨fun hyK => ⟨hyK, hK hyK, fun hz => hy ⟨hK hyK, hz⟩⟩, fun hyK => hyK.1⟩
  refine Integrable.mono' h1 ?_ ?_
  · rw [Measure.restrict_congr_set hKV]
    exact ((hu j).continuousOn.mono inter_subset_right).aestronglyMeasurable
      (hKc.measurableSet.inter hVo.measurableSet)
  · rw [ae_restrict_iff' hKc.measurableSet]
    filter_upwards [hae] with y hy hyK
    have hz : (A.chart j).symm y ∉ Z := fun hz => hy ⟨hK hyK, hz⟩
    have hr1 := hr _ hz
    have hr0 : 1 ≤ r ((A.chart j).symm y) := le_trans (Real.one_le_exp zero_le_one) hr1
    have hc : cut Z univ r ((A.chart j).symm y) = r ((A.chart j).symm y) :=
      indicator_of_mem (show _ ∈ univ ∩ Zᶜ from ⟨mem_univ _, hz⟩) _
    have hDy := (hD y (hK hyK)).ne'
    have he : cut Z univ r ((A.chart j).symm y) * locDens A (fun _ => Om) j y *
        (|C| * (locDens A (fun _ => Om) j y)⁻¹) = |C| * r ((A.chart j).symm y) := by
      rw [hc]; field_simp
    rw [he, Function.comp_apply, Real.norm_eq_abs]
    calc |u ((A.chart j).symm y)| ≤ C * Real.log (r ((A.chart j).symm y)) := hb _ hz
      _ ≤ |C| * Real.log (r ((A.chart j).symm y)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.log_nonneg hr0)
      _ ≤ |C| * r ((A.chart j).symm y) :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (by linarith)) (abs_nonneg C)
end GlobalTheory.Mean4O
