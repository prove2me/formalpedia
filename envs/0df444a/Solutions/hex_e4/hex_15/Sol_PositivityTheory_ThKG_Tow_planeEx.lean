-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.planeEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:02:34.830661+00:00
-- url     : https://prove2.me/submissions/77502ed5-d63e-459b-801e-484edd1d413e

import Definitions.hex_3e.hex_d6.Def_Development_WeilBound_ThetaLifts_TowerModels_TowerCodimensionTwoOf
import Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
import Definitions.hex_9e.hex_f9.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneSkew
import Definitions.hex_81.hex_4b.Def_Development_WeilBound_ThetaLifts_TowerModels_StabEx
import Definitions.hex_c8.hex_15.Def_Development_WeilBound_ThetaLifts_TowerModels_ModelEx
import Definitions.hex_af.hex_a1.Def_Development_WeilBound_ThetaLifts_TowerModels_WeilExOf
import Definitions.hex_ad.hex_d0.Def_Development_WeilBound_ThetaLifts_TowerModels_TowerCodimensionTwo
import Theorems.hex_df.hex_fb.Thm_PositivityTheory_ThKG_Tow_planeHerm
import Theorems.hex_dd.hex_75.Thm_PositivityTheory_ThKG_Tow_planeSkew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace PositivityTheory.ThKG.Tow
theorem _root_.solution : PlaneEx := ⟨planeHerm, planeSkew⟩
end PositivityTheory.ThKG.Tow
