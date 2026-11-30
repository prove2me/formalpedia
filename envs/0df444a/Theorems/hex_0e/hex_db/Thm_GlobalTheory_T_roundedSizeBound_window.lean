-- Prove2me | Theorems.hex_0e.hex_db.Thm_GlobalTheory_T_roundedSizeBound_window
-- name    : GlobalTheory.T.roundedSizeBound_window
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:29:42.966879+00:00
-- url     : https://prove2.me/theorems/0edbe1d6-4e98-5b8c-bd32-ab1f07895923
-- title:
--   T: rounded Size Bound window
-- statement:
--   The T construction uses the rounded Size Bound window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParametersRoundedSizeBoundWindowStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParametersRoundedSizeBoundWindowStatement.lean#L8-L9

import Mathlib
import Definitions.hex_69.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizeBoundWindow
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersRoundedSizeBoundWindowStatement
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

theorem GlobalTheory.T.roundedSizeBound_window : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ), Roomy L C → L.sc.b - ((D.R.t : ℝ) + 1) / 2 ≤ (bHat L : ℝ) ∧ (bHat L : ℝ) ≤ L.sc.b - ((D.R.t : ℝ) + 1) / 2 + 1 := by sorry
