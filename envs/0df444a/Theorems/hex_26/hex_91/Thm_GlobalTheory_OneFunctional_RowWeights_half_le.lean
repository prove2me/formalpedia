-- Prove2me | Theorems.hex_26.hex_91.Thm_GlobalTheory_OneFunctional_RowWeights_half_le
-- name    : GlobalTheory.OneFunctional.RowWeights.half_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:04:15.668675+00:00
-- url     : https://prove2.me/theorems/26915240-9748-57d0-82a0-af6a98788a66
-- title:
--   Row Weights: half le
-- statement:
--   The Row Weights construction uses the half le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L50-L54

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.RowWeights

theorem GlobalTheory.OneFunctional.RowWeights.half_le {z w : ℤ} (h : (z : ℚ) + 1 / 2 < w) : (z : ℚ) + 1 / 2 ≤ w - 1 / 2 := by sorry
