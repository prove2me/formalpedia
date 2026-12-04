-- Prove2me | solution 1 for GlobalTheory.T.summable_schwartz_of_summable_seminorms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:31:31.306477+00:00
-- url     : https://prove2.me/submissions/9bd520df-e677-48bf-967b-0157ae9b9e25

import Mathlib
import Definitions.hex_f9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzOfSummableSeminorms
import Mathlib
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowForm
import Definitions.hex_d1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzOfSummableSeminormsStatement
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_ConvSeries_summable_of_summable_seminorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ → SchwartzMap E ℂ),
    (∀ k n, Summable (fun j => SchwartzMap.seminorm ℂ k n (t j))) → Summable t := by
  first | exact @GlobalTheory.ConvSeries.summable_of_summable_seminorm | exact GlobalTheory.ConvSeries.summable_of_summable_seminorm | (intros; apply GlobalTheory.ConvSeries.summable_of_summable_seminorm <;> assumption)
end _root_.GlobalTheory.T
