-- Prove2me | Theorems.hex_35.hex_05.Thm_GlobalTheory_HTW_pageWord_box
-- name    : GlobalTheory.HTW.pageWord_box
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:03.149146+00:00
-- url     : https://prove2.me/theorems/3505d9e6-76c3-5379-96ac-c6d7840eb676
-- title:
--   HTW: page Word box
-- statement:
--   The HTW construction uses the page Word box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordBox.lean#L14-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordBox.lean#L14-L68

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersRoundedSizeBoundWindowStatement
import Definitions.hex_1d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxNonThickSizeShiftedValueAndBoundsStatement
import Definitions.hex_8b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FloorSizeBoundsNotThickEmbeddingStatement
import Definitions.hex_3a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FloorSizeBoundsAtThickEmbeddingStatement
import Definitions.hex_ed.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.pageWord_box : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG),
    Roomy L C → (pageWord L j ε τ φ).Box := by sorry
