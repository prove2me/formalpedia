-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:17:35.521136+00:00
-- url     : https://prove2.me/submissions/00dd8715-6e0d-427e-a0a1-3707bbc2989f

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
import Theorems.hex_89.hex_f7.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_wa_rW
import Theorems.hex_fd.hex_52.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_gW_fW
import Theorems.hex_0b.hex_ce.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_gW_inj
import Theorems.hex_76.hex_90.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_gW_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution : LeafWData := by
  intro d R _
  exact ⟨ExcisionChartRatio.rW d R, ExcisionChartRatio.gW d R, ExcisionChartRatio.wa_rW, ExcisionChartRatio.gW_fW, ExcisionChartRatio.gW_inj, ExcisionChartRatio.gW_surj⟩
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
