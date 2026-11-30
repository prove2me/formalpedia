-- Prove2me | Theorems.hex_04.hex_b7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_Z_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.Z_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:33:22.579086+00:00
-- url     : https://prove2.me/theorems/04b71e65-73b2-411b-bbf0-851125df6dc8
-- title:
--   Dimension Constant Bounds: Z eq
-- statement:
--   The Dimension Constant Bounds construction uses the Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DimensionConstantBounds.lean#L116-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DimensionConstantBounds.lean#L116-L116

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.Z_eq {D : D7} (L : SizeData₂ D) : Z L = zBase L := by sorry
