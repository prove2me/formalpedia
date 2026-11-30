-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBandEnergy_chartDens_energy_9946afa6fa29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:32:59.002137+00:00
-- url     : https://prove2.me/submissions/d52fa669-8572-44b2-86c3-07d44c45f100

import Mathlib
import Definitions.hex_86.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandEnergy
import Definitions.hex_5d.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandAbsEnergy
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormEnergyDensNonneg
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
import Theorems.hex_82.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_sheet_energy_9bcb421e6557
import Theorems.hex_5c.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_linEval_eq_one_74b6c19cd173
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_1e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_sheetSum_eq_sum_7191afe3cbd4
import Theorems.hex_ff.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_analyticAt_sheet_3053da288b28
import Theorems.hex_63.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_contDiffOn_log_dualNorm_a92d55d266bf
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
open GroundTheory.Heights₂.Heights.SliceBandEnergy
variable {n : ℕ}
open Classical
namespace GroundTheory.Heights₂.Heights.SliceBandEnergy
theorem _root_.solution {e : ℕ} (h : HermNorm n) {J : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ : Fin n → ℂ}
    {A : Matrix (Fin (e + 1)) (Fin n) ℂ} (f : (Fin n → ℂ) → ℝ) {y : Fin (e + 1) → ℂ}
    (hfin : (fibre (J ⊔ Ideal.span {linForm ℓ - 1}) A y).Finite) :
    chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A f
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => f x * Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x)) y =
      ∑ x ∈ hfin.toFinset, if hs : ∃ s, IsSheetAt (J ⊔ Ideal.span {linForm ℓ - 1}) A x s then
        f x * gradDens (fun _ : Fin e => (fun x => Real.log (h.dualNorm x)) ∘ hs.choose)
          ((fun x => Real.log (h.dualNorm x)) ∘ hs.choose) ((fun x => Real.log (h.dualNorm x)) ∘ hs.choose) y
        else 0 := by
  unfold chartDens
  rw [CutOffDominated.sheetSum_eq_sum _ hfin, CutOffDominated.sheetSum_eq_sum _ hfin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Set.Finite.mem_toFinset] at hx
  obtain ⟨hxZ, hxy⟩ := hx
  split_ifs with hs
  · obtain ⟨U, hU, hxU, hd, hsx, -⟩ := hs.choose_spec
    have han : AnalyticAt ℂ hs.choose (A *ᵥ x) := FormIntegralPositivity.analyticAt_sheet hs.choose_spec
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := linEval_eq_one hxZ
      simp [linEval] at this
    have hT : ContDiffAt ℝ 2 ((fun x => Real.log (h.dualNorm x)) ∘ hs.choose) (A *ᵥ x) := by
      refine ContDiffAt.comp (A *ᵥ x) ?_ ((han.restrictScalars (𝕜 := ℝ)).contDiffAt)
      rw [hsx]
      exact ((contDiffOn_log_dualNorm h).contDiffAt (isOpen_compl_singleton.mem_nhds hx0)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have := sheet_energy (fun x => Real.log (h.dualNorm x)) hs.choose (A *ᵥ x) hT (f x)
    rw [hsx] at this
    subst hxy
    rw [← this]
  · simp
end GroundTheory.Heights₂.Heights.SliceBandEnergy
