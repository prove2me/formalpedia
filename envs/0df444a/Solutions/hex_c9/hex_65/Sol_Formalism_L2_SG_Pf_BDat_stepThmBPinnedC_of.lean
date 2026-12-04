-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BDat.stepThmBPinnedC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:17:53.73321+00:00
-- url     : https://prove2.me/submissions/e66025f7-1cba-41cf-8bb5-f3e6037a3031

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_39.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesSh
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Theorems.hex_de.hex_f9.Thm_Formalism_L2_SG_Pf_BDat_cl_le_m
import Theorems.hex_9d.hex_58.Thm_Formalism_L2_SG_Pf_BDat_normalized_amplitude_hypotheses_hold
import Theorems.hex_e3.hex_20.Thm_Formalism_L2_SG_Pf_BDat_hypTT_of
import Theorems.hex_3a.hex_59.Thm_Formalism_L2_SG_Pf_BDat_tr_pos
import Theorems.hex_14.hex_3b.Thm_Formalism_L2_SG_ThmBUse_point_sum_of_theoremB
import Theorems.hex_88.hex_97.Thm_Formalism_MainNotions_BridgeLemma_stdOfHyp_rec
import Theorems.hex_97.hex_b1.Thm_Formalism_MainNotions_BridgeLemma_std_kaS
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9f.hex_2d.Thm_P2M_Formalism_L2_SG_ThmBUse_J2of_nonneg__c077035f634c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open scoped ENNReal
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDat
open scoped Classical
open Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.BDat
theorem _root_.solution (hB : Formalism.L2.SG.ThmBUse.JointNormBoundUniform) (hA : AmpUnif) (hTF : TFrameUnif) (hP : PtUnif)
    (hR : RowBDataUnif) : StepThmBPinnedC := by
  intro Cg cb Cw cT CT C0 A
  obtain ⟨C1, Cn, c₀, d₀, hR2⟩ := hR Cg cb Cw cT CT C0
  obtain ⟨Ca, -, a₀, b₀, hA2⟩ := hA Cg cb Cw cT CT C0 C1
  obtain ⟨e₀, f₀, hTF2⟩ := hTF Cg cb Cw cT CT C0
  obtain ⟨g₀, h₀, hP2⟩ := hP Cg cb Cw cT CT C0
  obtain ⟨Cb, Cg₀, hB1⟩ := hB (A : ℝ) (|CT| + 1 / 8 + 2 * |Cg|)
  have hCB : 0 ≤ max 0 Cb * max 2 Cw + |Ca| + |Cn| := by
    have h1 : 0 ≤ max 0 Cb := le_max_left _ _
    have h2 : 0 ≤ max 2 Cw := le_trans (by norm_num) (le_max_left _ _)
    have := mul_nonneg h1 h2
    positivity
  refine ⟨max 0 Cb * max 2 Cw + |Ca| + |Cn|, hCB, max a₀ (max c₀ (max e₀ g₀)),
    max 8 (max (128 * max Cg₀ 0) (max b₀ (max d₀ (max f₀ h₀)))), ?_⟩
  intro C' Cl hC' hCl D large₂ X Y u u' hctx hb X0 ψ hBT sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hBO ν hpin νL ng
  have hC'a : a₀ ≤ C' := le_trans (le_max_left _ _) hC'
  have hC'c : c₀ ≤ C' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC'
  have hC'e : e₀ ≤ C' := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hC'
  have hC'g : g₀ ≤ C' := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hC'
  have hCl8 : 8 ≤ Cl := le_trans (le_max_left _ _) hCl
  have hCls : 128 * max Cg₀ 0 ≤ Cl := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCl
  have hClb : b₀ ≤ Cl :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hCl
  have hCld : d₀ ≤ Cl := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hCl
  have hClf : f₀ ≤ Cl := le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hCl
  have hClh : h₀ ≤ Cl := le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hCl
  have hH : Cnt.Hyp0 D large₂ C' Cl Cg cb Cw cT CT C0 := hctx.1
  have hTT := hypTT_of hctx.2.1
  obtain ⟨hT, hT'⟩ := tr_pos hctx.2.1
  have hm := cl_le_m hH
  have hs0 : 0 ≤ max Cg₀ 0 := le_max_right _ _
  have hmR : (128 : ℝ) * |max Cg₀ 0| ≤ D.R.m := by rw [abs_of_nonneg hs0]; linarith
  have hmR' : |max Cg₀ 0| ≤ D.R.m := by rw [abs_of_nonneg hs0]; linarith
  have hβ2 : (2 : ℝ) ≤ max 2 Cw := le_max_left _ _
  have hCh0 : (0 : ℝ) ≤ |CT| + 1 / 8 + 2 * |Cg| := by positivity
  have hChT : CT ≤ max 2 Cw * (|CT| + 1 / 8 + 2 * |Cg|) := by
    have h1 : |CT| + 1 / 8 + 2 * |Cg| ≤ max 2 Cw * (|CT| + 1 / 8 + 2 * |Cg|) := by nlinarith
    have h2 : CT ≤ |CT| + 1 / 8 + 2 * |Cg| := by have := le_abs_self CT; have := abs_nonneg Cg; linarith
    linarith
  have hChg : 1 / 8 + 2 * Cg ≤ max 2 Cw * (|CT| + 1 / 8 + 2 * |Cg|) := by
    have h1 : |CT| + 1 / 8 + 2 * |Cg| ≤ max 2 Cw * (|CT| + 1 / 8 + 2 * |Cg|) := by nlinarith
    have h2 : 1 / 8 + 2 * Cg ≤ |CT| + 1 / 8 + 2 * |Cg| := by have := le_abs_self Cg; have := abs_nonneg CT; linarith
    linarith
  have hStd := Formalism.MainNotions.BridgeLemma.stdOfHyp_rec D large₂ C' Cl Cg cb Cw cT CT C0 (|CT| + 1 / 8 + 2 * |Cg|) (max Cg₀ 0)
    (max Cg₀ 0) (max 2 Cw) hCl8 hCh0 hβ2 (le_max_right _ _) hChT hChg hmR hmR'
  have hka := (Formalism.MainNotions.BridgeLemma.std_kaS hH hCl8).1
  have hRow := hR2 C' Cl hC'c hCld D large₂ X Y u u' hctx hb X0 ψ hBT sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hBO ν hpin
  have hTB : 0 ≤ Real.exp ((max 0 Cb * max 2 Cw + |Ca| + |Cn|) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 5 * D.R.f *
      Real.log large₂.sc.b) * Ire := mul_nonneg (Real.exp_pos _).le hRow.1
  exact Formalism.L2.SG.ThmBUse.point_sum_of_theoremB (Y.tO u u') (NOf2 Y u u' νL ν ng) (hB1 (max Cg₀ 0) (le_max_left _ _) D)
    (fun γ => Formalism.L2.SG.ThmBUse.J2of_nonneg' Y u u' ν γ) hTB
    (normalized_amplitude_hypotheses_hold Y u u' A hH hTT hT hT' (hA2 C' Cl hC'a hClb D large₂) hStd (hTF2 C' Cl hC'e hClf D large₂)
      (hP2 C' Cl hC'g hClh D large₂ X Y u u' hctx) ν νL ng hRow hs0 hka (by linarith))
end Formalism.L2.SG.Pf.BDat
