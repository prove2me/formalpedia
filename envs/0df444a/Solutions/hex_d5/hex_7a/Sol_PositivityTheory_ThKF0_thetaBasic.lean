-- Prove2me | solution 1 for PositivityTheory.ThKF0.thetaBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:26.073268+00:00
-- url     : https://prove2.me/submissions/54b5b1b4-289a-41ae-b23f-a1b118022577

import Definitions.hex_5c.hex_43.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaBasicOf
import Definitions.hex_97.hex_50.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepresentationPointwiseArchimedeanDecayBound
import Definitions.hex_de.hex_48.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaBasic
import Theorems.hex_76.hex_bd.Thm_PositivityTheory_ThKF0_thetaBasic_of
import Theorems.hex_5a.hex_e1.Thm_PositivityTheory_ThKF0_weil_rep_rapid_decay_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open PositivityTheory PositivityTheory.ThKF0
namespace PositivityTheory.ThKF0
theorem _root_.solution : GlobalTheory.ThK.ThetaBasic := thetaBasic_of weil_rep_rapid_decay_height
end PositivityTheory.ThKF0
