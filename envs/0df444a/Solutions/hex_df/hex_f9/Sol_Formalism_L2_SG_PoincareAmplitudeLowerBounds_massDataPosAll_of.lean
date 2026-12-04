-- Prove2me | solution 1 for Formalism.L2.SG.PoincareAmplitudeLowerBounds.massDataPosAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:40:53.438242+00:00
-- url     : https://prove2.me/submissions/a7b4ca8a-8b08-45d6-95da-3055eccdca40

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_5a.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXCovolPos
import Definitions.hex_6c.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXHaarPos
import Definitions.hex_52.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstT
import Definitions.hex_82.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_MassDataPosAllOf
import Theorems.hex_0c.hex_dd.Thm_Formalism_L2_SG_Pf_MassDataX_recPosC_of_dv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_a7.hex_f2.Thm_Formalism_L2_SG_Pf_MassDataPos_cooOf_pos
import Theorems.hex_ca.hex_08.Thm_Formalism_L2_SG_Pf_MassDataPos_massDataPosC_of
import Theorems.hex_da.hex_eb.Thm_Formalism_L2_SG_Pf_MassDataPos_quotVolPosC_of
import Theorems.hex_ca.hex_27.Thm_Formalism_L2_SG_Pf_MassDataX_covolPosC_of
import Theorems.hex_47.hex_a9.Thm_Formalism_L2_SG_Pf_MassDataX_locHaarPosC_holds
import Theorems.hex_68.hex_5b.Thm_Formalism_L2_SG_WConst_kapN_pos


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareAmplitudeLowerBounds
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SpectralTiesReal
open Formalism.L2.SG.DataInst Formalism.L2.SG.CntLocal Formalism.L2.SG.RowsConc Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.PoincareAmplitudeLowerBounds
theorem _root_.solution (hP : ProdConvAll) (hSW : PI.VolStabS.MassDataS.SWXS) (hDv : Formalism.L2.SG.Pf.MassDataX.DvPosC)
    (hDN : DensNonnegAll) : MassDataPosAll := by
  intro D T u u' X0 C Th Q i0 i0' νq Lsp ϖ hne hst hCT hdet hC hTh _
  have hK : T.X.LevelSubgroupNormalized := hCT.1
  have hV : 0 < T.X.volK2 := ENNReal.toReal_pos hK.2.2.1.ne' hK.2.2.2.ne
  have hX : Formalism.L2.SG.TypedSets.HypX T.X T.hb (T.Y.FN u) (T.Y.FN u') u u' :=
    ⟨T.measTie, hK, T.Y.FN_fund u, T.Y.FN_fund u'⟩
  exact Formalism.L2.SG.Pf.MassDataPos.massDataPosC_of (hL := Formalism.L2.SG.Pf.MassDataX.locHaarPosC_holds ..)
    (hCv := Formalism.L2.SG.Pf.MassDataX.covolPosC_of (hSW := hSW) (hψ := T.ψ_char) (hC := T.measCompat)
      (hT := T.measTie) (hdet := hdet) ..)
    (hQv := Formalism.L2.SG.Pf.MassDataPos.quotVolPosC_of T.X T.hb T.Y u u' X0 T.ψ _ _ C Th _ Q _ _ i0 i0' νq hK hV)
    (hR := Formalism.L2.SG.Pf.MassDataX.recPosC_of_dv T.X T.hb T.Y.hK _ _ u u' X0 T.ψ _ _ C Th _ Q _ _ i0 i0' νq hDv hX)
    (hP := hP D T u u' hne hst) (hCoo := Formalism.L2.SG.Pf.MassDataPos.cooOf_pos T.X u u')
    (hκ := Formalism.L2.SG.WConst.kapN_pos) (hsd := hDN D T u u' Lsp ϖ) (hC := hC) (hTh := hTh) ..
end Formalism.L2.SG.PoincareAmplitudeLowerBounds
