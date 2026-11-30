-- Prove2me | solution 1 for LateralTheory.E.LSurjChartPf.FiniteGraphChart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:56.510758+00:00
-- url     : https://prove2.me/submissions/1922b7a8-3272-40ce-9116-04e11a9cd355

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Mathlib
import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
import Theorems.hex_01.hex_19.Thm_LateralTheory_E_LSurjChartPf_zmt_etale_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.LSurjChartPf
theorem _root_.solution (hP : GraphPatch) : FiniteGraphChart := by
  intro A _ I A' _ _ _ φ
  exact hP A I A' φ (fun q hq _ => zmt_etale_at A A' q)
end LateralTheory.E.LSurjChartPf
