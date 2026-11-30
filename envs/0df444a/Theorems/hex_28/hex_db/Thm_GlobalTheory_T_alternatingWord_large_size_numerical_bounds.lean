-- Prove2me | Theorems.hex_28.hex_db.Thm_GlobalTheory_T_alternatingWord_large_size_numerical_bounds
-- name    : GlobalTheory.T.alternatingWord_large_size_numerical_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:01:32.108569+00:00
-- url     : https://prove2.me/theorems/28db31d8-4767-5870-95ef-572c01f80d6d
-- title:
--   T: alternating Word large size numerical bounds
-- statement:
--   The T construction uses the alternating Word large size numerical bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlternatingWordLargeSizeNumericalBoundsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlternatingWordLargeSizeNumericalBoundsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordLargeSizeNumericalBounds
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_30.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordLargeSizeNumericalBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.alternatingWord_large_size_numerical_bounds : ∀ (l : ℕ) (B η S M b : ℝ), 11 ≤ l → 100 ≤ B → 0 ≤ η → 0 ≤ S → 2 * η + S ≤ B / 10 → |M - B| ≤ η → |b - B| ≤ η → (M + S) / 2 ≤ b ∧ 2 * ((M + S + η) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 + 3 + (Real.logb l (2 * (M + S + η)) + 1)) + η + 1 ≤ b := by sorry
