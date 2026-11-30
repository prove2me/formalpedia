-- Prove2me | Theorems.hex_44.hex_22.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_half_f
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.half_f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:06:10.739719+00:00
-- url     : https://prove2.me/theorems/4422baf0-8b64-5c75-abfc-2bc07c88594d
-- title:
--   Dimension Constant Bounds: half f
-- statement:
--   The Dimension Constant Bounds construction uses the half f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DimensionConstantBounds.lean#L148-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DimensionConstantBounds.lean#L148-L149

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.half_f (D : D7) : (D.R.f : ℝ) / 2 = D.R.n := by sorry
