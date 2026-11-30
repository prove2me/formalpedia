-- Prove2me | Theorems.hex_0b.hex_5f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitColumnClasses_splitsCompletely_g
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses.splitsCompletely_g
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:51:09.04677+00:00
-- url     : https://prove2.me/theorems/0b5fdb30-2a55-4b9f-8ffa-62c7f0b09e4c
-- title:
--   Split Column Classes: splits Completely g
-- statement:
--   The Split Column Classes construction uses the splits Completely g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SplitColumnClasses.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SplitColumnClasses.lean#L15-L16

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG

theorem GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses.splitsCompletely_g (D : D7) (i : Fin 2) : SplitsCompletely D.host.E (D.host.g i) := by sorry
