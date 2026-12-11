-- Prove2me | solution 1 for GlobalTheory.Fc.Ind.pRows_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:54:23.722491+00:00
-- url     : https://prove2.me/submissions/1d9d90d0-e327-4910-90d6-4702043275dc

import Mathlib
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelRowsEqDimensionAllStatement
import Definitions.hex_c0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfAllPartProperties
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_02.hex_7c.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_sep
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_89.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sep
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_d0.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_Arith_Lev_DGamLcm_ok
import Theorems.hex_34.hex_f1.Thm_Formalism_MainNotions_Gaps_T0_SumDat_Ok_d0
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_38.hex_b8.Thm_GlobalTheory_LocDerExt_sep
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
import Theorems.hex_24.hex_80.Thm_GlobalTheory_T_base_level_rows_eq_dimension_all
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Ind
namespace GlobalTheory.Fc.Ind
theorem _root_.solution : ∀ (D : D7) (O : Obj D) (c : ℝ) (b : Ind.Part D O c), Ind.PFire D O c b → Ind.PRB D O c b →
    Ind.PPA D O c b → Ind.PFrames D O c b → Ind.PDiv D O c b → Ind.PNmj D O c b → Formalism.BasicNotions.GoodFTAll D → b.pt.Ties →
    Ind.PRows D O c b := by
  intro D O c b hF hB hP hFr hD hN hG hT
  exact
    { exAt := hF.1
      jEvBar := hF.2.1
      geoAct := hF.2.2.1
      evInj := hF.2.2.2
      ioExt := hB.ioExt
      oneMap := hB.oneMap
      prim := hP.1
      sep := hP.2
      ok := b.ok1
      framesOK := b.B.Q.frames hFr
      divRows := hD
      psi := b.psi
      d0 := GlobalTheory.T.base_level_rows_eq_dimension_all D O c b
      export_ := hN
      goodFT := hG
      w1 := fun w hw => ((b.muDef 0 0).2.2.2 w).2 hw
      ties := hT }
end GlobalTheory.Fc.Ind
