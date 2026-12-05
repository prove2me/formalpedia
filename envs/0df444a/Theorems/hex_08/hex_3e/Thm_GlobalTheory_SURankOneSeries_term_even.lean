-- Prove2me | Theorems.hex_08.hex_3e.Thm_GlobalTheory_SURankOneSeries_term_even
-- name    : GlobalTheory.SURankOneSeries.term_even
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:45:50.064794+00:00
-- url     : https://prove2.me/theorems/083e21b5-ad5e-5dc6-8f3a-f7339e2af7a4
-- title:
--   SURank One Series: term even
-- statement:
--   The SURank One Series construction uses the term even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumSu21RankOneSeriesDifferences.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumSu21RankOneSeriesDifferences.lean#L9-L13

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_63.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumSu21RankOneSeriesDifferences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.SURankOneSeries

theorem GlobalTheory.SURankOneSeries.term_even (q z : ℂ) (hq : q ≠ 0) (i : ℕ) :
    (z / q ^ 2) ^ (2 * i) * q ^ (2 * i + 2 * (2 * i / 2)) = (z ^ 2) ^ i := by sorry
