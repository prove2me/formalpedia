-- Prove2me | Theorems.hex_3f.hex_5d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_SmallPrimeSharpAt_weak
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TameGeneratorWindow.SmallPrimeSharpAt.weak
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:51:11.665295+00:00
-- url     : https://prove2.me/theorems/3f5d5b93-d85e-4e38-b49a-6e09f463902e
-- title:
--   Small Prime Sharp At: weak
-- statement:
--   The Small Prime Sharp At construction uses the weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/TameGeneratorWindow.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/TameGeneratorWindow.lean#L140-L141

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TameGeneratorWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TameGeneratorWindow
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField

theorem GlobalTheory.IndefiniteRowSideFullHecke.TameGeneratorWindow.SmallPrimeSharpAt.weak {D : D7} {L : SizeData₂ D} {C8 : ℝ} (h : SmallPrimeSharpAt L C8) : SmallPrimeAt L := by sorry
