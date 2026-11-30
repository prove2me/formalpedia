-- Prove2me | Theorems.hex_32.hex_b4.Thm_GlobalTheory_SphRatio_log_ratio_add_le
-- name    : GlobalTheory.SphRatio.log_ratio_add_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:15:41.755984+00:00
-- url     : https://prove2.me/theorems/32b458ff-203e-4478-a0ee-0e7d932c5b3a
-- title:
--   Sph Ratio: log ratio add le
-- statement:
--   The Sph Ratio construction uses the log ratio add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LogUnitarySphereVolumeProductRatioLeLargeRank.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LogUnitarySphereVolumeProductRatioLeLargeRank.lean#L51-L65

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LogUnitarySphereVolumeProductRatioLeLargeRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SphRatio

theorem GlobalTheory.SphRatio.log_ratio_add_le (n q : ℕ) (a : ℝ) (hn : 18 ≤ n) (ha : a ≤ q) (hq : (n : ℝ) / 2 ≤ q)
    (j : ℕ) : Real.log (sphV (q + j) / sphV q) ≤
      j * (Real.log (2 * Real.pi) - a * Real.log (n / (2 * Real.pi * Real.exp 1))) := by sorry
