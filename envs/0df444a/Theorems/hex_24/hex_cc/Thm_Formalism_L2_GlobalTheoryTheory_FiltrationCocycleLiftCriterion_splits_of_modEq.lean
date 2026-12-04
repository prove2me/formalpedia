-- Prove2me | Theorems.hex_24.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_splits_of_modEq
-- name    : Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.splits_of_modEq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:19:43.60285+00:00
-- url     : https://prove2.me/theorems/24ccb90a-6b4f-5f5d-b8bb-c1bb33f05a61
-- title:
--   Filtration Cocycle Lift Criterion: splits of mod Eq
-- statement:
--   The Filtration Cocycle Lift Criterion construction uses the splits of mod Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/ModEqOfNormOneMod.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/ModEqOfNormOneMod.lean#L16-L19

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_a8.hex_35.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_EqZeroOfNegEq
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ShortIntervalPrimes NumberField

theorem Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.splits_of_modEq (D : D7) (hC : CycSplit) {p : ℕ} (hp : p.Prime) (h1 : p ≡ 1 [MOD NE D]) :
    SplitsCompletely D p := by sorry
