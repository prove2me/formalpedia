-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.chart_equations_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:59.290477+00:00
-- url     : https://prove2.me/submissions/5668ae90-8f43-4c34-9117-1bec39ac4c5e

import Definitions.hex_6b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfCapJoints
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
import Definitions.hex_c9.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothAtBuiltPlace
import Theorems.hex_c8.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_capelli_words_holds
import Theorems.hex_4d.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_chartEqs_of_capJoints
import Theorems.hex_05.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_left_capelli_words_holds
import Theorems.hex_74.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_right_capelli_words_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution : ChartEqs :=
  chartEqs_of_capJoints capelli_words_holds right_capelli_words_holds left_capelli_words_holds
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
