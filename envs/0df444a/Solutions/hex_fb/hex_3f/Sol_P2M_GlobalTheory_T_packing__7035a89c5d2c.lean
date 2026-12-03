-- Prove2me | solution 1 for P2M_GlobalTheory_T_packing__7035a89c5d2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T04:47:55.588349+00:00
-- url     : https://prove2.me/submissions/a8b80b5b-95f8-4229-b059-4e9cade181eb

import Mathlib
import Definitions.hex_e3.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PackingAlt
import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_be.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PackingStatement
import Theorems.hex_ab.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Small_packing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PackingStatement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Small.packing | exact GlobalTheory.CompanionTheory.Ar.Small.packing | (intros; apply GlobalTheory.CompanionTheory.Ar.Small.packing <;> assumption)
end _root_.GlobalTheory.T
