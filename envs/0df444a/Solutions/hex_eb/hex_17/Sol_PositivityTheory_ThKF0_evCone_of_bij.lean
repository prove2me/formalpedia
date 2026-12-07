-- Prove2me | solution 1 for PositivityTheory.ThKF0.evCone_of_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:35:43.495741+00:00
-- url     : https://prove2.me/submissions/d8e7f2d3-7fee-4f77-bec9-d30a3baadf88

import Definitions.hex_d2.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvChange
import Definitions.hex_eb.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvStmt
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelTwoPlanes
import Definitions.hex_e8.hex_c9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerTwoPlanes
import Definitions.hex_4d.hex_06.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerSkewPlaneUnique
import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul
import Theorems.hex_6a.hex_50.Thm_PositivityTheory_ThKF0_Top_isEv_comp
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_21.hex_fc.Thm_PositivityTheory_ThKF0_Change_change_core
import Theorems.hex_31.hex_af.Thm_PositivityTheory_ThKF0_adapted_plane_model_compatibility
import Theorems.hex_c0.hex_9f.Thm_PositivityTheory_ThKF0_adapted_plane_model_evaluation_eq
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
theorem _root_.solution (hb : EvBij) : EvCone := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP n₁ d₁ X₁ W₁ H H' i₀ i₁ j₀ j₁ M₁ hH hH' hM₁
  refine ⟨?_, ?_⟩
  · obtain ⟨Ma, e₂, hMa, h₂⟩ :=
      adapted_plane_model_compatibility F E σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M M₁ hP.base hP.herm hP.skew hP.good hH hH' hM₁
    obtain ⟨e₁, h₁, hbij⟩ := hb F E σ B n d X W M χX χW om r s r' s' hP Ma hMa
    obtain ⟨ei₁, ev₁, hs₁, -, hv₁, hl₁⟩ := change_core hP.base.std hP.good hMa h₁ hbij
    exact ⟨_, isEv_comp h₁ ei₁ ev₁ hs₁ hv₁ hl₁ h₂⟩
  · obtain ⟨Ma, e₂, hMa, h₂⟩ :=
      adapted_plane_model_evaluation_eq F E σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M M₁ hP.base hP.herm hP.skew hP.good hH hH' hM₁
    obtain ⟨e₁, h₁, hbij⟩ := hb F E σ B n d X W M χX χW om r s r' s' hP Ma hMa
    obtain ⟨ei₁, ev₁, hs₁, -, hv₁, hl₁⟩ := change_core hP.base.std hP.good hMa h₁ hbij
    exact ⟨_, isEv_comp h₁ ei₁ ev₁ hs₁ hv₁ hl₁ h₂⟩
end PositivityTheory.ThKF0
