-- Prove2me | Theorems.hex_14.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CenteredPerpendicularSets_normAt_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets.normAt_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:38:35.652224+00:00
-- url     : https://prove2.me/theorems/14c42db6-805d-50c6-8dfc-63d8f7a79bab
-- title:
--   Centered Perpendicular Sets: norm At zero
-- statement:
--   The Centered Perpendicular Sets construction uses the norm At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/CenteredPerpendicularSets.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/CenteredPerpendicularSets.lean#L61-L62

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets
open Formalism.MainNotions.S GlobalTheory.Count
variable (I : AutInst)

theorem GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets.normAt_zero (x : I.GA) : normAt I x 0 = 0 := by sorry
