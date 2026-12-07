-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.chapter_eight_zero_scale_is_branching_scale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:50:03.137931+00:00
-- url     : https://prove2.me/submissions/f5aac8ba-a8c8-4c3a-89c5-cbd88e064f0b

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08
open Kyprianou.Ch10.StageD (IsScaleFunction)

theorem solution
    (T : Mechanism.Parameters) (hk : T.killing = 0)
    (ψ V : ℝ → ℝ)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T θ.toNNReal)
    (hV : IsQScale ψ 0 V) :
    Continuous (fun t : Time => V t) ∧ IsScaleFunction T 0 (fun t : Time => V t) := by
  refine ⟨hV.2.2.2.1.comp_continuous continuous_subtype_val (fun t => t.coe_nonneg),
    fun t => hV.2.2.1 t, ?_⟩
  intro θ hθ
  have hc : ConvexOn ℝ (Ici 0) ψ := by
    refine (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2.congr ?_
    intro z hz
    exact (hψ z hz).symm
  have hψ0 : ψ 0 = 0 := by
    rw [hψ 0 le_rfl]
    simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hθP : 0 < ψ θ := by simpa [hψ _ θ.coe_nonneg] using hθ
  have hP : Phi ψ 0 < (θ : ℝ) := by
    by_contra! hLe
    have hh := hc.le_on_segment (show (0 : ℝ) ∈ Ici 0 by simp)
      (show Phi ψ 0 ∈ Ici 0 from hV.1.2.1.1)
      (show (θ : ℝ) ∈ segment ℝ 0 (Phi ψ 0) by
        rw [segment_eq_Icc hV.1.2.1.1]
        exact ⟨θ.coe_nonneg,hLe⟩)
    rw [hψ0,hV.1.2.1.2,max_self] at hh
    exact hθP.not_ge hh
  obtain ⟨hInt,hEq⟩ := hV.2.2.2.2.2 _ θ.coe_nonneg hP
  simp only [NNReal.coe_zero,sub_zero] at *
  have hψθ : ψ (θ : ℝ) = Mechanism.psi T θ := by simpa only [Real.toNNReal_coe] using hψ θ θ.coe_nonneg
  rw [← hψθ, one_div, ← hEq,
    integral_eq_lintegral_of_nonneg_ae (f := fun z : ℝ => Real.exp (-(θ : ℝ)*z) * V z)
      (Eventually.of_forall fun z => mul_nonneg (Real.exp_nonneg _) (hV.2.2.1 z))
      hInt.aestronglyMeasurable]
  have hlin : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(θ : ℝ)*z) * V z)) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hInt.aestronglyMeasurable
      (Eventually.of_forall fun z => mul_nonneg (Real.exp_nonneg _) (hV.2.2.1 z))).mpr hInt
  rw [ENNReal.ofReal_toReal hlin]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  simp [ENNReal.ofReal_mul (Real.exp_nonneg _),Real.coe_toNNReal _ (le_of_lt hz), neg_mul]

