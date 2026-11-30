-- Prove2me | Theorems.hex_02.hex_ee.Thm_GlobalTheory_AlmostEt_exists_lt_one_lt_pow
-- name    : GlobalTheory.AlmostEt.exists_lt_one_lt_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:39:52.476142+00:00
-- url     : https://prove2.me/theorems/02eeb853-3ad3-5bfb-ba39-f3302ecb900f
-- title:
--   Almost Et: exists lt one lt pow
-- statement:
--   The Almost Et construction uses the exists lt one lt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedFieldAlmostEtaleOfMovesIntegers.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedFieldAlmostEtaleOfMovesIntegers.lean#L11-L16

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_9a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeparatingFamilySumClosedUnderProdStatement
import Definitions.hex_12.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleOfMovesIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
open Topology

theorem GlobalTheory.AlmostEt.exists_lt_one_lt_pow (r : ℝ≥0) (hr : r < 1) (k : ℕ) : ∃ t : ℝ≥0, t < 1 ∧ r < t ^ k := by sorry
