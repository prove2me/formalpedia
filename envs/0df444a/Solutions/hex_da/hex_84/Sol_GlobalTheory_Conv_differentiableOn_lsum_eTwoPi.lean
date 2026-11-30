-- Prove2me | solution 1 for GlobalTheory.Conv.differentiableOn_lsum_eTwoPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T14:42:50.003482+00:00
-- url     : https://prove2.me/submissions/d74233e8-4d95-4e72-9ccf-c4922581358d

import Mathlib
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemPuncturedRingIffPowerSeriesPart
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Theorems.hex_f2.hex_19.Thm_GlobalTheory_Conv_analyticOnNhd_lsum_eTwoPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries LaurentSeries Topology
open Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (eTwoPi SumsAt)
noncomputable section
open GlobalTheory GlobalTheory.Conv
namespace GlobalTheory.Conv
theorem _root_.solution {T : ℝ} {s : ℂ⸨X⸩} (hs : s ∈ halfRing T) :
    DifferentiableOn ℂ (fun w => lsum s (eTwoPi w)) {w : ℂ | T < w.im} :=
  (analyticOnNhd_lsum_eTwoPi hs).differentiableOn
end GlobalTheory.Conv
