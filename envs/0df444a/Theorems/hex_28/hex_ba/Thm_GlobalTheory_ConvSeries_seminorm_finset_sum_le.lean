-- Prove2me | Theorems.hex_28.hex_ba.Thm_GlobalTheory_ConvSeries_seminorm_finset_sum_le
-- name    : GlobalTheory.ConvSeries.seminorm_finset_sum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:48:25.05064+00:00
-- url     : https://prove2.me/theorems/28ba23b7-111b-5bb6-bb90-760c9d69b858
-- title:
--   Conv Series: seminorm finset sum le
-- statement:
--   The Conv Series construction uses the seminorm finset sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzOfSummableSeminorms.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzOfSummableSeminorms.lean#L8-L16

import Mathlib
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowForm
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_f9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzOfSummableSeminorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ConvSeries

theorem GlobalTheory.ConvSeries.seminorm_finset_sum_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℂ (SchwartzMap E ℂ)) (u : Finset ℕ) (t : ℕ → SchwartzMap E ℂ) :
    p (∑ j ∈ u, t j) ≤ ∑ j ∈ u, p (t j) := by sorry
