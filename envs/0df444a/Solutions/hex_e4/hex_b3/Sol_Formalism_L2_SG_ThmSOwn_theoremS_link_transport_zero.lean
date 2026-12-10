-- Prove2me | solution 1 for Formalism.L2.SG.ThmSOwn.theoremS_link_transport_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:06.322436+00:00
-- url     : https://prove2.me/submissions/ab96d4c5-8847-4a08-af01-8ee05d8028ca

import Mathlib
import Definitions.hex_07.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinal
import Definitions.hex_53.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_CovolumeGaugeFrames
import Definitions.hex_e6.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarVolPf
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_0a.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_CountT
import Theorems.hex_38.hex_57.Thm_Formalism_L2_SG_ThmSOwn_rowsTiePT_of
import Theorems.hex_b1.hex_36.Thm_Formalism_L2_SG_ThmSOwn_linkS_concreteEvP
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a5.hex_75.Thm_Formalism_L2_SG_Closed_KppOffC_holds
import Theorems.hex_4b.hex_b4.Thm_Formalism_L2_SG_KappaOffDiagonal_kloostermanDiagonal_of_type
import Theorems.hex_b2.hex_75.Thm_Formalism_L2_SG_Pf_finXC_of
import Theorems.hex_fd.hex_6c.Thm_Formalism_L2_SG_RowsConc_diagonal_contribution_of_equal_words
import Theorems.hex_26.hex_01.Thm_Formalism_L2_SG_ThmSOwn_absConvTied_holds
import Theorems.hex_3c.hex_b3.Thm_Formalism_L2_SG_ThmSOwn_closed_clDiag_of_selOK
import Theorems.hex_b6.hex_e3.Thm_Formalism_L2_SG_ThmSOwn_closed_of_th
import Theorems.hex_35.hex_d9.Thm_Formalism_L2_SG_ThmSOwn_closed_with
import Theorems.hex_0a.hex_76.Thm_Formalism_L2_SG_ThmSOwn_concEv_of_sel
import Theorems.hex_d3.hex_4d.Thm_Formalism_L2_SG_ThmSOwn_hypOwnE_kppDiag
import Theorems.hex_97.hex_ae.Thm_Formalism_L2_SG_ThmSOwn_hypOwnE_kppOff
import Theorems.hex_99.hex_20.Thm_Formalism_L2_SG_ThmSOwn_hypOwnS_off
import Theorems.hex_22.hex_8f.Thm_Formalism_L2_SG_ThmSOwn_kExpTied_holds
import Theorems.hex_02.hex_a6.Thm_Formalism_L2_SG_ThmSOwn_selOK_of
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.StandardLattice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (C0 : ℝ)
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc]
namespace Formalism.L2.SG.ThmSOwn
theorem _root_.solution (𝒞 : FamClass) (sel : SSel 𝒞)
    (hWu : Formalism.L2.SG.Pf.WuDecayOfGap) (hRF : Formalism.L2.SG.RowsDef.RowsFinDim)
    (hLoc : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      Formalism.L2.SG.Pf.LocCP.LocTied (Fm.D x i))
    (hInst : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      InstTie ((sel Fm hc).2 x hx h0 i).X.B.I)
    (hTF : Closed 𝒞 fun Fm _ => PX.TFrame Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0)
    (c30 : List ℝ → CountingConstants) (h1 : 1 ≤ C0)
    (hc30 : ∀ {eps : ℝ} (Fm : FamP eps), 0 ≤ (c30 Fm.cOut).C ∧ 2 * (Fm.CYL + 1) ≤ (c30 Fm.cOut).A)
    (hRes : Closed 𝒞 fun Fm _ => ResidEv Fm)
    (hTy : Formalism.L2.SG.KappaOffDiagonal.TypeC) (hNG : Formalism.L2.SG.RowsConc.RowNGC) (hM : Formalism.L2.SG.RowsConc.RowMainEqC)
    (hLp : LoopRowS C0 𝒞 sel)
    (hO : Closed 𝒞 fun Fm _ => ∀ hc : 𝒞 Fm, TheoremSSelected Fm C0 (sel Fm hc))
    (S30 : Closed 𝒞 fun Fm _ => CountE.ShareFamilyAtConstant PLevT Fm (c30 Fm.cOut).Cres (c30 Fm.cOut).n0 (c30 Fm.cOut).A
      (c30 Fm.cOut).Cb (c30 Fm.cOut).C (c30 Fm.cOut).c (c30 Fm.cOut).cb)
    (A30 : Closed 𝒞 fun Fm _ => PlaceDegreeData.AdmF Fm (c30 Fm.cOut).Cres) :
    Closed 𝒞 fun Fm _ => TuSize Fm → Formalism.MainNotions.LinkS Fm C0 :=
  have hFX := Formalism.L2.SG.Pf.finXC_of hWu hRF
  have hOK := selOK_of C0 hFX hWu sel hLoc hTF
  have hE : Closed 𝒞 fun Fm _ => ConcEv C0 Fm :=
    closed_with hOK (fun _ => 0) (fun _ => 0) fun Fm _ hc h _ _ _ => concEv_of_sel C0 (h hc)
  have hRows : Closed 𝒞 fun Fm _ => ∃ xR : ℝ, ∀ x ≥ xR, Fm.x1 < x → ∀ i : Fm.Ix x, ∃ X : RowsAut,
      CountE.RowsTieP PLevT (Fm.D x i) X :=
    closed_of_th (fun _ => 0) (fun _ => 0) fun Fm _ hc _ _ _ =>
      ⟨(sel Fm hc).1, fun x hx0 hx i => ⟨_, rowsTiePT_of ((sel Fm hc).2 x hx hx0 i) (hInst Fm hc x hx hx0 i)⟩⟩
  linkS_concreteEvP PLevT 𝒞 C0 c30 h1 hc30 hRes hRows (hypOwnE_kppOff C0 Formalism.L2.SG.Closed.KppOffC_holds hE)
    (hypOwnE_kppDiag C0 (Formalism.L2.SG.KappaOffDiagonal.kloostermanDiagonal_of_type hTy) absConvTied_holds hE)
    (hypOwnS_off C0 Formalism.L2.SG.Closed.KppOffC_holds kExpTied_holds absConvTied_holds sel hOK hO)
    (closed_clDiag_of_selOK C0 (Formalism.L2.SG.RowsConc.diagonal_contribution_of_equal_words hNG hM) kExpTied_holds absConvTied_holds sel hOK hLp) S30 A30
end Formalism.L2.SG.ThmSOwn
