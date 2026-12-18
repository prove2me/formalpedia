-- Prove2me | solution 1 for GlobalTheory.Top.wire_sel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:51:19.091819+00:00
-- url     : https://prove2.me/submissions/169d44f3-834e-43eb-b29d-f40b3197d851

import Mathlib
import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_7d.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSISel
import Definitions.hex_b4.hex_ed.Def_Formalism_LocalToGlobal_BaseRankEqOfRealisation
import Definitions.hex_5f.hex_1d.Def_Formalism_LocalToGlobal_Wire4F
import Definitions.hex_1d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WireSel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c0.hex_39.Thm_Formalism_IndefR_LevelRealisationRankEquality_base_rank_eq_of_realisation
import Theorems.hex_da.hex_b8.Thm_Formalism_IndefR_LevelRealisationRankEquality_tupAllUsed_of_real
import Theorems.hex_6f.hex_cc.Thm_Formalism_L2_DIV_DivRows3G_toRows
import Theorems.hex_41.hex_4f.Thm_Formalism_L2_DIV_DivTied3_toRows
import Theorems.hex_2b.hex_68.Thm_Formalism_L2_DIV_PsiPPTie_lvl
import Theorems.hex_9a.hex_e8.Thm_Formalism_L2_DIV_dcPt_of_G
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_ff.hex_9f.Thm_Formalism_L2_Top3_BridgeRestT_toRows
import Theorems.hex_f6.hex_09.Thm_Formalism_L2_Top3_BridgeRest_toRows
import Theorems.hex_21.hex_7c.Thm_Formalism_L2_Top4Wire2_wire4F
import Theorems.hex_b5.hex_65.Thm_Formalism_L2_Top4_RemainingDivisionBounds_toRows
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT Formalism.L2.Top3 Formalism.L2.Top4
set_option maxHeartbeats 1000000
namespace GlobalTheory.Top
theorem _root_.solution : ∀ (𝒜 : FamClass)
    (sel : Formalism.L2.TSel 𝒜)
    (selS : SelS 𝒜 sel)
    (selP : BaseLevelCompatibleSelection 𝒜 sel)
    (selDH : SelDH 𝒜 sel)
    (selC : ColumnCompatibleSelection 𝒜 sel selP)
    (selB : SelB 𝒜 sel selS selP selDH selC)
    (hTw : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (h : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      Formalism.L2.DIV.TieTwRec (Fm.L x i) (selP Fm hc x hx h i).1.S0.Tw)
    (hPA : PrimAll sel (selIOf selB))
    (hDivG : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (h : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      Formalism.L2.DIV.DivRows3G (selP Fm hc x hx h i).1)
    (hDcPtG : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (h : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      Formalism.L2.DIV.DcPtG (selP Fm hc x hx h i).1), Wire4 sel selS selP selDH selC (selKOf selB) (selIOf selB) hPA (fun Fm hc x hx h i C CH => Formalism.L2.Top4Wire2.DefRowsF (selIOf selB) Fm hc x hx h i C CH) (OneMapOf selB) 2 := by
  intro 𝒜 sel selS selP selDH selC selB hTw hPA hDivG hDcPtG
  haveI : ∀ {eps : ℝ} (Fm : FamP eps) (x : ℝ) (i : Fm.Ix x), NumberField.IsTotallyComplex (Fm.D x i).what₂.LL :=
    fun Fm x i => (Fm.D x i).tcLL
  have hDivR : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (h : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      Formalism.L2.DIV.DivRows3 (Fm.D x i) (selP Fm hc x hx h i).1.A3 (selP Fm hc x hx h i).1.P0 (selP Fm hc x hx h i).1.ψ0 (selP Fm hc x hx h i).1.Ps
        (selP Fm hc x hx h i).1.ψs (selP Fm hc x hx h i).1.Zs (selP Fm hc x hx h i).1.S0 (selP Fm hc x hx h i).1.S1 (Fm.ex x hx i).p0 (selP Fm hc x hx h i).1.C (selP Fm hc x hx h i).1.NuC (selP Fm hc x hx h i).1.I :=
    fun Fm hc x hx h i => (hDivG Fm hc x hx h i).toRows (Formalism.IndefR.LevelRealisationRankEquality.tupAllUsed_of_real (selB Fm hc x hx h i).Q)
  have hDcPt : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (h : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      Formalism.L2.Rows.RowsHoldDcPt3 (selP Fm hc x hx h i).1 :=
    fun Fm hc x hx h i => Formalism.L2.DIV.dcPt_of_G (Formalism.IndefR.LevelRealisationRankEquality.tupAllUsed_of_real (selB Fm hc x hx h i).Q) (hDcPtG Fm hc x hx h i)
  have hD0 : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (h : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      (Fm.D x i).what₂.D0 = ((selP Fm hc x hx h i).1.A3.A.fam.R (selP Fm hc x hx h i).1.A3.A.fam.μ0).dZ
        ((selP Fm hc x hx h i).1.A3.A.fam.lvl (selP Fm hc x hx h i).1.P0 (selP Fm hc x hx h i).1.ψ0)
        ((selP Fm hc x hx h i).1.Zs.Z (selP Fm hc x hx h i).1.A3.A.fam.μ0) :=
    fun Fm hc x hx h i => Formalism.IndefR.LevelRealisationRankEquality.base_rank_eq_of_realisation (selB Fm hc x hx h i).Q
  intro eps Fm hc CH
  exact Formalism.L2.Top4Wire2.wire4F (selIOf selB) hPA (OneMapOf selB) 2 (by norm_num) hTw hD0 hDcPt hDivR Fm hc CH
end GlobalTheory.Top
