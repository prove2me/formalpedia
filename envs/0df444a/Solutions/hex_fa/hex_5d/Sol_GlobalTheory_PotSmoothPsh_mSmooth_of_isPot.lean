-- Prove2me | solution 1 for GlobalTheory.PotSmoothPsh.mSmooth_of_isPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:35.791477+00:00
-- url     : https://prove2.me/submissions/1892f99f-e891-49ed-acd1-abb306915f0b

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
import Theorems.hex_17.hex_09.Thm_GlobalTheory_PotSmoothPsh_cInfAt_log
import Theorems.hex_a2.hex_c7.Thm_GlobalTheory_PotSmoothPsh_h_pos_of_isPot
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_iff_generatesAt_inv
import Theorems.hex_d2.hex_e9.Thm_GlobalTheory_ChernWeilLine_cInfAt_pn_of_isPot
import Theorems.hex_43.hex_91.Thm_GlobalTheory_ChernWeilLine_pn_pos_of_isPot
import Theorems.hex_b0.hex_e9.Thm_GlobalTheory_CxPts_cInfAt_iff_smoothOn
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_45.hex_f9.Thm_GlobalTheory_ProjVar_Var_pn_frame
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open Filter Topology GlobalTheory.ChartGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PotSmoothPsh
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}
namespace GlobalTheory.PotSmoothPsh
theorem _root_.solution {m : (cxSt F).Met Y (I.ε a) Δ} {Q : LocPot (M.X a)} (hQ : IsPot (I.pt a) m Q)
    (hQ' : IsPotential (M.A a) Q) : Var.mSmooth Y (I.ε a) Δ m := by
  refine ⟨fun y _ => h_pos_of_isPot I a hQ (Var.mem_eqnSet Δ y), fun g => ?_⟩
  refine (cInfAt_iff_smoothOn (Y.an (I.ε a)) (isOpen_univ.inter (Var.isOpen_eqnSet Δ g))).1 fun y hy => ?_
  have hgen := CartierDiv.isEqn_iff_generatesAt_inv.1 hy.2
  have hc := GlobalTheory.ChernWeilLine.cInfAt_pn_of_isPot I a hQ hQ' hgen
  refine ((cInfAt_log hc (GlobalTheory.ChernWeilLine.pn_pos_of_isPot I a hQ hgen)).neg).congr ?_
  filter_upwards [(Var.isOpen_eqnSet Δ g).mem_nhds hy.2] with z hz
  have h2 := Var.pn_frame (m := m) hz
  rw [Units.val_inv_eq_inv_val] at h2
  show -Real.log (m.h g z) = _
  rw [← h2]
  rfl
end GlobalTheory.PotSmoothPsh
