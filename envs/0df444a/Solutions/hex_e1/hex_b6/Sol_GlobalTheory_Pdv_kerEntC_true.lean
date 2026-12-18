-- Prove2me | solution 1 for GlobalTheory.Pdv.kerEntC_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T03:17:18.529893+00:00
-- url     : https://prove2.me/submissions/bde87a26-dcc0-40c7-8e07-da081a80c734

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNatCastEqOne
import Definitions.hex_51.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntryHypOfTrueColumnChoicesStatement
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_d9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedThKerEntC
import Definitions.hex_eb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoicesKernelDatumAdaptedBases
import Theorems.hex_b8.hex_29.Thm_GlobalTheory_Pdv_KerScale_basOk_scB
import Theorems.hex_06.hex_07.Thm_GlobalTheory_Pdv_KerScale_kerEntHyp_scB
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_e4.hex_56.Thm_Formalism_L2_Ker_kfTieOf_un
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b4.hex_2e.Thm_GlobalTheory_KForm_EntTrue_rhoAlg_std
import Theorems.hex_c3.hex_30.Thm_GlobalTheory_KerRescale_tauEmb_mem
import Theorems.hex_c3.hex_bb.Thm_GlobalTheory_Mem_Col2_KerEntTrue_adaptedTh_kerEntC
import Theorems.hex_3d.hex_31.Thm_GlobalTheory_Mem_Col2_KerEntTrue_rhoAlg_std
import Theorems.hex_23.hex_fb.Thm_GlobalTheory_Mem_Col2_TC_AdaptedBases_dgenUnitAd
import Theorems.hex_57.hex_ff.Thm_GlobalTheory_Mem_Col2_TC_AdaptedBases_exists_sys
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_T_kernelEntryHyp_of_trueColumnChoices
import Theorems.hex_a8.hex_c3.Thm_GlobalTheory_T_toy_entPl_canOnto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Pdv
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (l0 : I.Law0 l) (Y : DivX (I.rec7 l Z)) (O : ∀ u a, GL3Theta.LiftObj (I.rec7 l Z) ((I.rec7 l Z).chTw u a)) (Pl : Examples₂.EntPl (I.rec7 l Z)), I.QpIs Y.Qp → I.StdO l Z Y.Qp O → (∀ u a i, i < B.R.m → UnfIsAll (O u a) i) → ColIn.JetsIn I → ∃ (Bs : PlaceMatrixFamily (I.rec7 l Z)) (h : KerEntHyp Pl O Bs Y (I.tw l l0 Z)), EntOk (kerEntC Pl O Bs h) O := by
  intro B X I hok hp l Z l0 Y O Pl hq hs hu hj
  choose Pm h1 h2 h3 using GlobalTheory.Mem.Col2.TC.AdaptedBases.exists_sys Pl O
  have hU := GlobalTheory.Mem.Col2.TC.AdaptedBases.dgenUnitAd Pl O
  have hB : BasOk Pl O (fun u μ w i c τ => (Pm w u μ i c τ).map (Formalism.MainNotions.TaylorLogMetric.tauEmb _ (Pl.lam w) τ)) :=
    fun u μ w i hi c τ => h1 w u μ i hi c τ
  have hC := GlobalTheory.T.toy_entPl_canOnto _ Pl
  have hR : ∀ u μ, GL3Columns.RhoAlg (O u μ) := fun u μ => KerEntTrue.rhoAlg_std I hok hp l Z hs u μ
  have h0 := GlobalTheory.T.kernelEntryHyp_of_trueColumnChoices I hok hp l Z l0 Y O Pl _ hq hs hB
    (fun u a w _ i _ c τ j k => GlobalTheory.KerRescale.tauEmb_mem Pl w τ (Pm w u a i c τ j k)) hu hj
  have ha := GlobalTheory.KerRescale.norm_adUnit Pl O hU
  have hBs := GlobalTheory.Pdv.KerScale.basOk_scB Pl O _ _ ha hB
  have h := GlobalTheory.Pdv.KerScale.kerEntHyp_scB Pl O _ _ ha hB hC hR h0
  have hA : AdaptedEnt Pl O (GlobalTheory.Pdv.KerScale.scB (GlobalTheory.KerRescale.adUnit Pl O)
      (fun u μ w i c τ => (Pm w u μ i c τ).map (Formalism.MainNotions.TaylorLogMetric.tauEmb _ (Pl.lam w) τ))) Y := fun w hw u μ _ =>
    ⟨Pm w u μ, h1 w u μ, h2 w u μ, h3 w u μ, fun i _ c τ => by
      show GlobalTheory.KerRescale.adUnit Pl O w u μ τ ^ i • _ = _
      unfold GlobalTheory.KerRescale.adUnit
      rw [if_pos hw]⟩
  exact ⟨_, h, ⟨fun u μ w _ => kfTieOf Pl O _ hBs hC h u μ w, fun u μ w _ => kfTieOf_un Pl O _ hBs hC h u μ (hR u μ) w⟩,
    KerEntTrue.adaptedTh_kerEntC hBs hA h⟩
end GlobalTheory.Pdv
