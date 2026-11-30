-- Prove2me | Theorems.hex_06.hex_89.Thm_GlobalTheory_HTW_pageWord_thick_iff
-- name    : GlobalTheory.HTW.pageWord_thick_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:56:42.740149+00:00
-- url     : https://prove2.me/theorems/0689e9cc-a67f-5aee-b939-9839bb0ca739
-- title:
--   HTW: page Word thick iff
-- statement:
--   The HTW construction uses the page Word thick iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordThickIffThickEmbedding.lean#L12-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordThickIffThickEmbedding.lean#L12-L75

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_69.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizeBoundWindow
import Definitions.hex_3a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FloorSizeBoundsAtThickEmbeddingStatement
import Definitions.hex_9e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxSizeAtNonThickPlaceLeAndBoundStatement
import Definitions.hex_55.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickIffThickEmbedding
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

theorem GlobalTheory.HTW.pageWord_thick_iff : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG),
    Roomy L C → ∀ i, (pageWord L j ε τ φ).thick i ↔ Thick D.host (letter τ φ i) := by sorry
