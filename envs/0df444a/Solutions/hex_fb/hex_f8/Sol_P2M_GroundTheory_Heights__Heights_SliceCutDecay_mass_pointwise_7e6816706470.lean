-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutDecay_mass_pointwise_7e6816706470
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:15:24.359486+00:00
-- url     : https://prove2.me/submissions/8eb8262f-2001-4e64-a463-63904fd07254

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
import Theorems.hex_9a.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_sheet_terms_ffeddc19f34a
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_1e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_sheetSum_eq_sum_7191afe3cbd4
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutDecay
variable {n e : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
namespace GroundTheory.Heights₂.Heights.SliceCutDecay
theorem _root_.solution (hchain : MaDensChain.Statement) (hA : IsFiniteProjection I A) (c S : ℝ)
    (hS : ∀ u, |deriv (prof c) u| ≤ S) (L : (Fin n → ℂ) → ℝ) (hL : SmoothNear (zeroSet I) L)
    (y : Fin (e + 1) → ℂ) :
    chartAbsDens I A (fun _ => 1) (vecCons (prof c ∘ L) fun _ => L) y ≤
      S * chartAbsDens I A (fun _ => 1) (fun _ => L) y +
        sheetSum I A (fun x s => |w₂ c (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y := by
  have hfin := IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hA y
  unfold chartAbsDens
  rw [CutOffDominated.sheetSum_eq_sum _ hfin, CutOffDominated.sheetSum_eq_sum _ hfin,
    CutOffDominated.sheetSum_eq_sum _ hfin, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Set.Finite.mem_toFinset] at hx
  split_ifs with hs
  · beta_reduce
    rw [one_mul, one_mul, (sheet_terms hchain c L hL hx hs.choose_spec).1]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hS _) (abs_nonneg _)
  · simp
end GroundTheory.Heights₂.Heights.SliceCutDecay
