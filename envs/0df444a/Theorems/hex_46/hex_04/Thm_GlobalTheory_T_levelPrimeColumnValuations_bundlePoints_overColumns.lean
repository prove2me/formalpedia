-- Prove2me | Theorems.hex_46.hex_04.Thm_GlobalTheory_T_levelPrimeColumnValuations_bundlePoints_overColumns
-- name    : GlobalTheory.T.levelPrimeColumnValuations_bundlePoints_overColumns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:37:26.117812+00:00
-- url     : https://prove2.me/theorems/4604b22f-9be2-54eb-8219-7f29853d136d
-- title:
--   T: level Prime Column Valuations bundle Points over Columns
-- statement:
--   The T construction uses the level Prime Column Valuations bundle Points over Columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeColumnValuationsBundlePointsOverColumnStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeColumnValuationsBundlePointsOverColumnStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeColumnValuationsBundlePointsOverColumn
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeColumnValuationsBundlePointsOverColumnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levelPrimeColumnValuations_bundlePoints_overColumns : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), AllBundlePointProperties.LevelPrimeColumnValuationsAtBundlePoints Q Lk := by sorry
