-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceLevelSet_proof_280ce4094558
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:46:04.599186+00:00
-- url     : https://prove2.me/submissions/a7963837-8733-493b-9064-e38e0caa1f30

import Mathlib
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_ea.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet
import Theorems.hex_4e.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_contDiff_smooth_9d83670dea3e
import Theorems.hex_7e.hex_61.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_hasCompactSupport_smooth_dba1d964d3f2
import Theorems.hex_98.hex_47.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_smooth_nonneg_3e807b67e7d4
import Theorems.hex_0f.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_integral_smooth_1bb5af48cef8
import Theorems.hex_15.hex_76.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_tendsto_smooth_4163c956f9c3
import Theorems.hex_5c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_sheetSum_abs_nonneg_f094eb38d4bd
import Theorems.hex_61.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_fatou_c6c64141e3ec
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceLevelSet
theorem _root_.solution (h₁ : SliceLevelSetSmooth.Statement) : SliceLevelSet.Statement := by
  intro n e h W g ℓ A ψ hW hg hℓ hA hψ hψs
  set a : ℝ → ℝ := fun r => |ψ r| with ha_def
  have ha : Continuous a := hψ.abs
  have has : HasCompactSupport a := hψs.comp_left (g := fun r : ℝ => |r|) abs_zero
  have ha0 : ∀ r, 0 ≤ a r := fun r => abs_nonneg _
  have hM0 : 0 ≤ ∫ y, chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
      (fun _ x => Real.log (h.dualNorm x)) y :=
    integral_nonneg fun y => SliceLevelSet.sheetSum_abs_nonneg _ y
  have hC : 0 ≤ (∫ y, chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
      (fun _ x => Real.log (h.dualNorm x)) y) * ∫ r, a r :=
    mul_nonneg hM0 (integral_nonneg ha0)
  have hk := fun k => h₁ n e h W g ℓ A (SliceLevelSet.smooth a k) hW hg hℓ hA
    (SliceLevelSet.contDiff_smooth ha k) (SliceLevelSet.hasCompactSupport_smooth has k)
    (SliceLevelSet.smooth_nonneg ha0 k)
  have habs : ∀ k, ∫ r, |SliceLevelSet.smooth a k r| = ∫ r, a r := fun k => by
    rw [← SliceLevelSet.integral_smooth ha has k]
    exact integral_congr_ae (ae_of_all _ fun r => abs_of_nonneg (SliceLevelSet.smooth_nonneg ha0 k r))
  have key := SliceLevelSet.fatou (IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hA)
    (fun x s y => gradDens (fun _ : Fin e => (fun x => Real.log (h.dualNorm x)) ∘ s)
      ((fun x => Real.log (h.dualNorm x)) ∘ s) ((fun x => Real.log (h.dualNorm x)) ∘ s) y)
    (fun x => Real.log (h.dualNorm x)) (SliceLevelSet.smooth a) a (SliceLevelSet.tendsto_smooth ha) hC
    (fun k => (hk k).1) (fun k => (habs k) ▸ (hk k).2)
  have hfun : ∀ (x : Fin n → ℂ) (c : ℝ), |a (Real.log (h.dualNorm x)) * c| = |ψ (Real.log (h.dualNorm x)) * c| :=
    fun x c => by simp only [ha_def, abs_mul, abs_abs]
  simp only [hfun] at key
  exact key
end SliceLevelSet
end GroundTheory.Heights₂.Heights
