-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutDecay_core_66bdedc24148
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:28:30.98241+00:00
-- url     : https://prove2.me/submissions/0028fe03-5799-4534-8e45-fdfe594d2420

import Mathlib
import Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_7e.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutDecay
import Theorems.hex_29.hex_35.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_contDiff_tau__0d030e778e2f
import Theorems.hex_53.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_tau__eq_zero_de79cdfdf2b7
import Theorems.hex_38.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_contDiff_prof_98af107a66f5
import Theorems.hex_21.hex_47.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_deriv_prof_197e08180908
import Theorems.hex_06.hex_82.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_sheetSum_nonneg_b775cc058dc3
import Theorems.hex_ab.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_continuous_w__22325d682841
import Theorems.hex_e6.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_continuous_w__bb0186cfeffe
import Theorems.hex_57.hex_83.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_hasCompactSupport_w__2119734aa078
import Theorems.hex_a5.hex_59.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_hasCompactSupport_w__441a19439636
import Theorems.hex_6e.hex_83.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_abs_w__5133e4aa451d
import Theorems.hex_26.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_abs_w__df7cb846193e
import Theorems.hex_fb.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_mass_pointwise_7e6816706470
import Theorems.hex_0c.hex_75.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_energy_pointwise_c2da45824084
import Theorems.hex_c0.hex_19.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_weight_pointwise_c816beaded7d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_7b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_measurable_sheetSum_0ce06e8414ea
import Theorems.hex_62.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_measurable_f92e47842fbb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutDecay
variable {n e : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
namespace GroundTheory.Heights₂.Heights.SliceCutDecay
theorem _root_.solution (hchain : MaDensChain.Statement) (hA : IsFiniteProjection I A) (L : (Fin n → ℂ) → ℝ)
    (hL : SmoothNear (zeroSet I) L) (hLm : Measurable L)
    (hMint : Integrable (chartAbsDens I A (fun _ => 1) (fun _ => L)))
    (hLS : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Integrable (fun y => sheetSum I A (fun x s =>
        |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) ∧
      (∫ y, sheetSum I A (fun x s => |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) ≤
        (∫ y, chartAbsDens I A (fun _ => 1) (fun _ => L) y) * ∫ r, |ψ r|) :
    ∃ C : ℝ, ∀ k : ℕ,
      (∫ y, chartAbsDens I A (fun _ => 1) (vecCons (prof ((k : ℝ) + 1) ∘ L) fun _ => L) y) ≤
          C / ((k : ℝ) + 1) ∧
        chartInt I A (fun _ => 1) (vecCons (fun x => (prof ((k : ℝ) + 1) ∘ L) x ^ 2 / 2) fun _ => L) -
            chartInt I A (prof ((k : ℝ) + 1) ∘ L) (vecCons (prof ((k : ℝ) + 1) ∘ L) fun _ => L) ≤
          C / ((k : ℝ) + 1) := by
  have hcs1 : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro isCompact_Icc fun u hu => tau'_eq_zero hu
  obtain ⟨S₁, hS₁⟩ := contDiff_tau'.continuous.bounded_above_of_compact_support hcs1
  have hS₁0 : 0 ≤ S₁ := (norm_nonneg _).trans (hS₁ 0)
  have hM0 : 0 ≤ ∫ y, chartAbsDens I A (fun _ => 1) (fun _ => L) y :=
    integral_nonneg fun y => sheetSum_nonneg _ y fun _ _ => abs_nonneg _
  have hK₁0 : 0 ≤ ∫ w, |deriv Real.smoothTransition w ^ 2| := integral_nonneg fun _ => abs_nonneg _
  have hK₂0 : 0 ≤ ∫ w, |deriv (deriv Real.smoothTransition) w| := integral_nonneg fun _ => abs_nonneg _
  set M := ∫ y, chartAbsDens I A (fun _ => 1) (fun _ => L) y with hM
  set K₁ := ∫ w, |deriv Real.smoothTransition w ^ 2| with hK₁
  set K₂ := ∫ w, |deriv (deriv Real.smoothTransition) w| with hK₂
  refine ⟨S₁ * M + M * K₂ + M * K₁, fun k => ?_⟩
  set c : ℝ := (k : ℝ) + 1 with hcdef
  have hc : 0 < c := by positivity
  have hSc : ∀ u, |deriv (prof c) u| ≤ S₁ / c := by
    intro u
    rw [deriv_prof, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / c)]
    have := hS₁ (2 - u / c)
    rw [Real.norm_eq_abs] at this
    calc 1 / c * |deriv Real.smoothTransition (2 - u / c)| ≤ 1 / c * S₁ :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = S₁ / c := by ring
  have hQ := hLS (w₂ c) (continuous_w₂ c) (hasCompactSupport_w₂ hc)
  have hP := hLS (w₁ c) (continuous_w₁ c) (hasCompactSupport_w₁ hc)
  rw [integral_abs_w₂ hc, ← hK₂] at hQ
  rw [integral_abs_w₁ hc, ← hK₁] at hP
  have hχm : Measurable (prof c ∘ L) := (contDiff_prof c).continuous.measurable.comp hLm
  have hm_meas : Measurable (chartAbsDens I A (fun _ => 1) (vecCons (prof c ∘ L) fun _ => L)) :=
    SheetSumMeasurable.measurable_sheetSum hA (fun u m => |u * m|)
      (continuous_fst.mul continuous_snd).abs.measurable measurable_const _
  have hbd_int := (hMint.const_mul (S₁ / c)).add hQ.1
  have hm_int : Integrable (chartAbsDens I A (fun _ => 1) (vecCons (prof c ∘ L) fun _ => L)) :=
    hbd_int.mono' hm_meas.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold chartAbsDens; exact sheetSum_nonneg _ y fun _ _ => abs_nonneg _)]
      exact mass_pointwise hchain hA c (S₁ / c) hSc L hL y)
  have hfin : (S₁ * M + M * K₂ + M * K₁) / c = S₁ / c * M + M * (K₂ / c) + M * (K₁ / c) := by ring
  have hK₁c : 0 ≤ M * (K₁ / c) := mul_nonneg hM0 (div_nonneg hK₁0 hc.le)
  have hK₂c : 0 ≤ S₁ / c * M + M * (K₂ / c) :=
    add_nonneg (mul_nonneg (div_nonneg hS₁0 hc.le) hM0) (mul_nonneg hM0 (div_nonneg hK₂0 hc.le))
  constructor
  · calc (∫ y, chartAbsDens I A (fun _ => 1) (vecCons (prof c ∘ L) fun _ => L) y)
        ≤ ∫ y, (S₁ / c * chartAbsDens I A (fun _ => 1) (fun _ => L) y +
            sheetSum I A (fun x s => |w₂ c (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) :=
          integral_mono hm_int hbd_int fun y => mass_pointwise hchain hA c (S₁ / c) hSc L hL y
      _ = S₁ / c * M + ∫ y, sheetSum I A
            (fun x s => |w₂ c (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y := by
          rw [integral_add (hMint.const_mul _) hQ.1, integral_const_mul]
      _ ≤ S₁ / c * M + M * (K₂ / c) := by linarith [hQ.2]
      _ ≤ (S₁ * M + M * K₂ + M * K₁) / c := by rw [hfin]; linarith
  · have ha_meas : Measurable
        (chartDens I A (fun _ => 1) (vecCons (fun x => (prof c ∘ L) x ^ 2 / 2) fun _ => L)) :=
      SheetSumMeasurable.measurable_sheetSum hA (fun u m => u * m)
        (continuous_fst.mul continuous_snd).measurable measurable_const _
    have hb_meas : Measurable (chartDens I A (prof c ∘ L) (vecCons (prof c ∘ L) fun _ => L)) :=
      SheetSumMeasurable.measurable_sheetSum hA (fun u m => u * m)
        (continuous_fst.mul continuous_snd).measurable hχm _
    have hb_int : Integrable (chartDens I A (prof c ∘ L) (vecCons (prof c ∘ L) fun _ => L)) :=
      hm_int.mono' hb_meas.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact weight_pointwise hA c L y)
    have hab_int : Integrable fun y =>
        chartDens I A (fun _ => 1) (vecCons (fun x => (prof c ∘ L) x ^ 2 / 2) fun _ => L) y -
          chartDens I A (prof c ∘ L) (vecCons (prof c ∘ L) fun _ => L) y :=
      hP.1.mono' (ha_meas.sub hb_meas).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact energy_pointwise hchain hA c L hL y)
    have ha_int : Integrable
        (chartDens I A (fun _ => 1) (vecCons (fun x => (prof c ∘ L) x ^ 2 / 2) fun _ => L)) :=
      (hab_int.add hb_int).congr (ae_of_all _ fun y => by simp)
    unfold chartInt
    rw [← integral_sub ha_int hb_int]
    calc _ ≤ ∫ y, sheetSum I A
            (fun x s => |w₁ c (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y :=
          integral_mono hab_int hP.1 fun y => (le_abs_self _).trans (energy_pointwise hchain hA c L hL y)
      _ ≤ M * (K₁ / c) := hP.2
      _ ≤ (S₁ * M + M * K₂ + M * K₁) / c := by rw [hfin]; linarith
end GroundTheory.Heights₂.Heights.SliceCutDecay
