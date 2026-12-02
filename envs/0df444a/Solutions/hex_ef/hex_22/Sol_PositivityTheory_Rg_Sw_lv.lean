-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.lv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:32:42.323606+00:00
-- url     : https://prove2.me/submissions/2e9689df-5e63-4b16-84e0-3bb505bc9666

import Definitions.hex_46.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_InGOne
import Definitions.hex_4d.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_Cayley
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_79.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_DpDual
import Definitions.hex_4e.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_FderivEqZeroOfVanish
import Definitions.hex_42.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SingToDiff
import Definitions.hex_ed.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TopComp
import Definitions.hex_16.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_InfInv
import Definitions.hex_60.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TsContinuousNU
import Definitions.hex_57.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TwoSided
import Theorems.hex_39.hex_1a.Thm_PositivityTheory_Rg_Sw_LVs_uAct
import Theorems.hex_cb.hex_40.Thm_PositivityTheory_Rg_Sw_LVs_singToDiff
import Theorems.hex_42.hex_bf.Thm_PositivityTheory_Rg_Sw_LVs_lv_of
import Theorems.hex_6a.hex_05.Thm_PositivityTheory_Rg_Sw_LVs_infInv
import Theorems.hex_aa.hex_f6.Thm_PositivityTheory_Rg_Sw_LVs_holZero
import Theorems.hex_db.hex_ce.Thm_PositivityTheory_Rg_Sw_LVs_holInt
import Theorems.hex_3a.hex_ce.Thm_PositivityTheory_Rg_Sw_LVs_dpDual
import Theorems.hex_10.hex_5d.Thm_PositivityTheory_Rg_Sw_LVs_djSec_of
import Theorems.hex_dc.hex_a3.Thm_PositivityTheory_Rg_Sw_LVs_cayley
import Theorems.hex_97.hex_6b.Thm_PositivityTheory_Rg_Sw_LVs_TC_topComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw
open LVs
theorem solution : LV := by
  first
  | exact (PositivityTheory.Rg.Sw.LVs.lv_of PositivityTheory.Rg.Sw.LVs.cayley PositivityTheory.Rg.Sw.LVs.uAct (PositivityTheory.Rg.Sw.LVs.djSec_of PositivityTheory.Rg.Sw.LVs.cayley) (PositivityTheory.Rg.Sw.LVs.dpDual PositivityTheory.Rg.Sw.LVs.cayley PositivityTheory.Rg.Sw.LVs.uAct) PositivityTheory.Rg.Sw.LVs.holInt PositivityTheory.Rg.Sw.LVs.holZero PositivityTheory.Rg.Sw.LVs.singToDiff PositivityTheory.Rg.Sw.LVs.TC.topComp PositivityTheory.Rg.Sw.LVs.infInv)
  | (intros; exact (PositivityTheory.Rg.Sw.LVs.lv_of PositivityTheory.Rg.Sw.LVs.cayley PositivityTheory.Rg.Sw.LVs.uAct (PositivityTheory.Rg.Sw.LVs.djSec_of PositivityTheory.Rg.Sw.LVs.cayley) (PositivityTheory.Rg.Sw.LVs.dpDual PositivityTheory.Rg.Sw.LVs.cayley PositivityTheory.Rg.Sw.LVs.uAct) PositivityTheory.Rg.Sw.LVs.holInt PositivityTheory.Rg.Sw.LVs.holZero PositivityTheory.Rg.Sw.LVs.singToDiff PositivityTheory.Rg.Sw.LVs.TC.topComp PositivityTheory.Rg.Sw.LVs.infInv))
  | (apply PositivityTheory.Rg.Sw.LVs.TC.topComp <;> first | assumption | infer_instance)
