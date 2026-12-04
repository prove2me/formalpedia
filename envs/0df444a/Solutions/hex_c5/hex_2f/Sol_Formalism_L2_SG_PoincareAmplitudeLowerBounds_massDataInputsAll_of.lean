-- Prove2me | solution 1 for Formalism.L2.SG.PoincareAmplitudeLowerBounds.massDataInputsAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:29.126051+00:00
-- url     : https://prove2.me/submissions/3f140952-2ce6-49f4-8d24-5e7fb83045a6

import Mathlib
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_d0.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealObjClosed
import Definitions.hex_b8.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarDisintegrationRealHolds
import Definitions.hex_7c.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcTieCOf
import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_e5.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedFinal
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Theorems.hex_34.hex_46.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_gSplitAll_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_fb.hex_ea.Thm_Formalism_L2_SG_LocVolKap_kapX
import Theorems.hex_2f.hex_14.Thm_Formalism_L2_SG_LocVol_locTieX_of
import Theorems.hex_f5.hex_d2.Thm_Formalism_L2_SG_LocVol_tCongX
import Theorems.hex_ee.hex_c2.Thm_Formalism_L2_SG_LocVol_typFacts_of
import Theorems.hex_53.hex_c9.Thm_Formalism_L2_SG_MassDataConc_inFormC_bCF
import Theorems.hex_fa.hex_e1.Thm_Formalism_L2_SG_Pf_LocVolPrim_primX
import Theorems.hex_0f.hex_ed.Thm_Formalism_L2_SG_Pf_NcAsm_kapN_ne
import Theorems.hex_1a.hex_23.Thm_Formalism_L2_SG_Pf_realObj_inNuX
import Theorems.hex_b9.hex_65.Thm_Formalism_L2_SG_SpectralTiesReal_massDataInputs_Y
import Theorems.hex_81.hex_b8.Thm_Formalism_L2_SG_SpectralTiesReal_pos_rho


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SpectralTiesReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareAmplitudeLowerBounds
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.DataInst Formalism.L2.SG.CntLocal Formalism.L2.SG.RowsConc Formalism.L2.SG.RealObj
open Formalism.L2.SG.TypedSets Formalism.L2.SG.MassDataConc Formalism.L2.SG.LocVol
namespace Formalism.L2.SG.PoincareAmplitudeLowerBounds
theorem _root_.solution (hPos : MassDataPosAll) (hV : MassDataVolAll) (hP : ProdConvAll) (hTy : TypedAll)
    (hInf : ∀ D : D7, Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (u u' : D.what₂.Word), InInfinityX X u u' 1)
    (hPrim : _root_.PI.LocFramePrim.Statement) : MassDataHypAll := by
  intro D T u u' X0 C Th Q i0 i0' νq Lsp ϖ hne hSt hGap hCT hdet hC hTh _ _ hii hPt hNu hϖ
  have hPs := hPos D T u u' X0 C Th Q i0 i0' νq Lsp ϖ hne hSt hCT hdet hC hTh hϖ
  have hH : HypX T.X T.hb (T.Y.FN u) (T.Y.FN u') u u' := ⟨T.measTie, hCT.1, T.Y.FN_fund u, T.Y.FN_fund u'⟩
  obtain ⟨hVo, hLS, hMs, hCo, hIx⟩ := hV D T u u' X0 (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p)
    C Th Q i0 i0' νq
  exact massDataInputs_Y T.X T.hb T.Y u u' X0 T.ψ _ C Th _ Q i0 i0' νq hPs
    (inFormC_bCF T.X T.hb T.Y.hK (T.Y.FN u) (T.Y.FN u') u u' X0 T.ψ (T.Y.tO u u') _ C Th _ Q T.Y.M T.Y.δ i0 i0' νq
      (ne_of_gt (pos_rho hPs)))
    (Formalism.L2.SG.Pf.realObj_inNuX T.X u u' 1) (hInf D hGap T.X u u')
    (Formalism.L2.SG.Pf.NcAsm.kapN_ne D) hH
    hVo T.ψ_char T.ψ_std T.measCompat hdet hLS hMs hCo hIx (hP D T u u' hne hSt) (hTy D T u u' X0 _ C Th Q i0 i0' νq)
    (locTieX_of T.X T.ψ u (T.locCompat u) (Formalism.L2.SG.Pf.LocVolPrim.primX T.X u hPrim))
    (locTieX_of T.X T.ψ u' (T.locCompat u') (Formalism.L2.SG.Pf.LocVolPrim.primX T.X u' hPrim))
    (typFacts_of T.X u u' (gSplitAll_holds D T) (tCongX T.X u u') (Formalism.L2.SG.LocVolKap.kapX T.X T.hb u u'))
end Formalism.L2.SG.PoincareAmplitudeLowerBounds
