-- Prove2me | solution 1 for PositivityTheory.ThKF0.evZero_of_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:45:14.308767+00:00
-- url     : https://prove2.me/submissions/9547d246-4411-4fc2-8911-6bb69e89a816

import Definitions.hex_d2.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvChange
import Definitions.hex_eb.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvStmt
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelTwoPlanes
import Definitions.hex_e8.hex_c9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerTwoPlanes
import Definitions.hex_4d.hex_06.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerSkewPlaneUnique
import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul
import Theorems.hex_9d.hex_9b.Thm_PositivityTheory_ThKF0_Top_vac_mem_SB
import Theorems.hex_6a.hex_50.Thm_PositivityTheory_ThKF0_Top_isEv_comp
import Theorems.hex_f2.hex_22.Thm_PositivityTheory_ThKF0_Top_polData_map
import Theorems.hex_81.hex_0f.Thm_PositivityTheory_ThKF0_Top_map_eq_of_smul
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_21.hex_fc.Thm_PositivityTheory_ThKF0_Change_change_core
import Theorems.hex_ca.hex_72.Thm_PositivityTheory_ThKF0_RealL_Test_map
import Theorems.hex_71.hex_4b.Thm_PositivityTheory_ThKF0_evaluation_at_zero_unique
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open Top Change
namespace PositivityTheory.ThKF0
theorem _root_.solution (hb : EvBij) (hDq : SchwartzDq) (hA : AdaptedModelEvaluationAtZero) : EvZero := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP d₁ X₁ W₁ H' i₀ i₁ M₁ hX hH hM₁
  subst X₁
  obtain ⟨Ma, e₂, hMa, h₂, ei₂, ev₂, hP₂, hv₂, hl₂⟩ :=
    hA F E σ B n d d₁ r s r' s' i₀ i₁ X W W₁ H' M M₁ hP.base hP.herm hP.skew hP.good hH hM₁
  obtain ⟨e₁, h₁, hbij⟩ := hb F E σ B n d X W M χX χW om r s r' s' hP Ma hMa
  obtain ⟨ei₁, ev₁, hs₁, hP₁, hv₁, hl₁⟩ := change_core hP.base.std hP.good hMa h₁ hbij
  have hE := isEv_comp h₁ ei₁ ev₁ hs₁ hv₁ hl₁ h₂
  have hmap : (PolData B M).map (e₂ ∘ₗ e₁) = PolData B M₁ := by
    rw [Submodule.map_comp, polData_map B M Ma (vac_mem_SB hP.good) e₁ ei₁ ev₁ (hP₁ hDq) hv₁ hl₁,
      polData_map B Ma M₁ (vac_mem_SB hMa) e₂ ei₂ ev₂ hP₂ hv₂ hl₂]
  refine ⟨⟨_, hE⟩, fun e he => ?_⟩
  obtain ⟨c, hc, hce⟩ := evaluation_at_zero_unique F E σ B n d d₁ r s r' s' i₀ i₁ X W W₁ H' M M₁ hP.base hP.herm hP.skew hP.good hH hM₁ _ e hE he
  rw [← hmap]
  exact map_eq_of_smul hc hce
end PositivityTheory.ThKF0
