-- Prove2me | solution 1 for GlobalTheory.CoordDivision.seg_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:41:59.265928+00:00
-- url     : https://prove2.me/submissions/c91068d7-9920-4ac9-9d4f-bc86190ca88e

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology Interval
open Filter Metric Set
open GlobalTheory GlobalTheory.CoordDivision
namespace GlobalTheory.CoordDivision
theorem _root_.solution {e : ℕ} (k : Fin e) (t : ℝ) {z : Fin e → ℂ} (hz : z k = 0) : seg k t z = z := by
  simp [seg, hz]
end GlobalTheory.CoordDivision
