-- Prove2me | Theorems.hex_38.hex_b4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_Sizes_halves
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.Sizes.halves
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:42:35.740346+00:00
-- url     : https://prove2.me/theorems/38b436f9-9025-5e68-9453-1fe6ad467506
-- title:
--   Sizes: halves
-- statement:
--   The Sizes construction uses the halves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DimensionConstantBounds.lean#L163-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DimensionConstantBounds.lean#L163-L172

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
open Formalism.BasicNotions Formalism.MainNotions.WeightFamilies NumberField

theorem GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.Sizes.halves {D : D7} {L : SizeData₂ D} {C : ℝ} (h : Sizes L C) :
    logdE D ≤ 4 * (D.R.f : ℝ) * L.sc.L ∧ |L.logDerivativeAtOne| ≤ 2 * L.sc.L := by sorry
