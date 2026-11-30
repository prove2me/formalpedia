-- Prove2me | solution 1 for P2M_LateralTheory_E_LSurjChartPf_LSurjChart_of__835ef8550293
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:54.087146+00:00
-- url     : https://prove2.me/submissions/c36ce74d-ee67-445a-bcff-6c909bcdf276

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Mathlib
import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts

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
theorem _root_.solution (hA : FiniteGraphChart) (hB : FiniteChartSurj) :
    LateralTheory.E.LChartPf.LSurjChart := by
  intro A _ I hI hid A' _ _ _ φ
  obtain ⟨S, hS, r, hr, hb⟩ := hA A I A' φ
  exact hB A I hI hid A' φ S hS r hr hb
end LateralTheory.E.LSurjChartPf
