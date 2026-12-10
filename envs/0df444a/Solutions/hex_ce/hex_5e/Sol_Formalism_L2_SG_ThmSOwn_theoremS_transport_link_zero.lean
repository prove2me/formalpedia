-- Prove2me | solution 1 for Formalism.L2.SG.ThmSOwn.theoremS_transport_link_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:05:12.286344+00:00
-- url     : https://prove2.me/submissions/a593e13e-d47e-4a66-959f-d3e05a41454c

import Mathlib
import Definitions.hex_0a.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_CountT
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_25.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSPos
import Theorems.hex_92.hex_6b.Thm_Formalism_L2_SG_ThmSOwn_hypOwnE_kppDiagP
import Theorems.hex_30.hex_20.Thm_Formalism_L2_SG_ThmSOwn_hypOwnL_diagP
import Theorems.hex_35.hex_86.Thm_Formalism_L2_SG_ThmSOwn_theoremS_link_concrete
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a5.hex_75.Thm_Formalism_L2_SG_Closed_KppOffC_holds
import Theorems.hex_b2.hex_75.Thm_Formalism_L2_SG_Pf_finXC_of
import Theorems.hex_b0.hex_97.Thm_Formalism_L2_SG_RowsPos_diagonal_positive_final
import Theorems.hex_c5.hex_91.Thm_Formalism_L2_SG_RowsPos_kernel_diagonal_positive
import Theorems.hex_26.hex_01.Thm_Formalism_L2_SG_ThmSOwn_absConvTied_holds
import Theorems.hex_b6.hex_e3.Thm_Formalism_L2_SG_ThmSOwn_closed_of_th
import Theorems.hex_35.hex_d9.Thm_Formalism_L2_SG_ThmSOwn_closed_with
import Theorems.hex_0a.hex_76.Thm_Formalism_L2_SG_ThmSOwn_concEv_of_sel
import Theorems.hex_97.hex_ae.Thm_Formalism_L2_SG_ThmSOwn_hypOwnE_kppOff
import Theorems.hex_99.hex_20.Thm_Formalism_L2_SG_ThmSOwn_hypOwnS_off
import Theorems.hex_22.hex_8f.Thm_Formalism_L2_SG_ThmSOwn_kExpTied_holds
import Theorems.hex_02.hex_a6.Thm_Formalism_L2_SG_ThmSOwn_selOK_of
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_11.hex_a9.Thm_P2M_Formalism_L2_SG_ThmSOwn_rowsTiePT__of_ef217c78e026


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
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
    (hQ : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      1 ≤ qqI ((sel Fm hc).2 x hx h0 i).X.B.I)
    (hTF : Closed 𝒞 fun Fm _ => PX.TFrame Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0)
    (c30 : List ℝ → CountingConstants) (h1 : 1 ≤ C0)
    (hc30 : ∀ {eps : ℝ} (Fm : FamP eps), 0 ≤ (c30 Fm.cOut).C ∧ 2 * (Fm.CYL + 1) ≤ (c30 Fm.cOut).A)
    (hRes : Closed 𝒞 fun Fm _ => ResidEv Fm)
    (hTy : Formalism.L2.SG.RowsPos.TypeP) (hNG : Formalism.L2.SG.RowsPos.RowNGP) (hM : Formalism.L2.SG.RowsPos.RowMainEqP)
    (hLp : LoopRowS C0 𝒞 sel)
    (hO : Closed 𝒞 fun Fm _ => ∀ hc : 𝒞 Fm, TheoremSSelected Fm C0 (sel Fm hc))
    (h30 : Closed 𝒞 fun Fm _ => CountE.CountAllPointsClass PLevT' Fm (c30 Fm.cOut).n0 (c30 Fm.cOut).A (c30 Fm.cOut).C
      (c30 Fm.cOut).c (c30 Fm.cOut).cb) :
    Closed 𝒞 fun Fm _ => TuSize Fm → Formalism.MainNotions.LinkS Fm C0 :=
  have hFX := Formalism.L2.SG.Pf.finXC_of hWu hRF
  have hOK := selOK_of C0 hFX hWu sel hLoc hTF
  have hE : Closed 𝒞 fun Fm _ => ConcEv C0 Fm :=
    closed_with hOK (fun _ => 0) (fun _ => 0) fun Fm _ hc h _ _ _ => concEv_of_sel C0 (h hc)
  have hRows : Closed 𝒞 fun Fm _ => ∃ xR : ℝ, ∀ x ≥ xR, Fm.x1 < x → ∀ i : Fm.Ix x, ∃ X : RowsAut,
      CountE.RowsTieP PLevT' (Fm.D x i) X :=
    closed_of_th (fun _ => 0) (fun _ => 0) fun Fm _ hc _ _ _ =>
      ⟨(sel Fm hc).1, fun x hx0 hx i =>
        ⟨_, rowsTiePT'_of ((sel Fm hc).2 x hx hx0 i) (hInst Fm hc x hx hx0 i) (hQ Fm hc x hx hx0 i)⟩⟩
  theoremS_link_concrete PLevT' 𝒞 C0 c30 h1 hc30 hRes hRows (hypOwnE_kppOff C0 Formalism.L2.SG.Closed.KppOffC_holds hE)
    (hypOwnE_kppDiagP C0 (Formalism.L2.SG.RowsPos.kernel_diagonal_positive hTy) absConvTied_holds hE)
    (hypOwnS_off C0 Formalism.L2.SG.Closed.KppOffC_holds kExpTied_holds absConvTied_holds sel hOK hO)
    (hypOwnL_diagP C0 (Formalism.L2.SG.RowsPos.diagonal_positive_final hNG hM) kExpTied_holds absConvTied_holds sel hOK hLp) h30
end Formalism.L2.SG.ThmSOwn
