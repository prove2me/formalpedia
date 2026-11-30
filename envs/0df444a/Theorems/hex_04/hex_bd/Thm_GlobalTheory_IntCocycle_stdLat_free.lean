-- Prove2me | Theorems.hex_04.hex_bd.Thm_GlobalTheory_IntCocycle_stdLat_free
-- name    : GlobalTheory.IntCocycle.stdLat_free
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:57.285733+00:00
-- url     : https://prove2.me/theorems/04bd8e9d-75bf-488d-ab8f-980d8708782b
-- title:
--   Int Cocycle: std Lat free
-- statement:
--   The Int Cocycle construction uses the std Lat free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCocycleCoboundary.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCocycleCoboundary.lean#L10-L13

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.IntCocycle

theorem GlobalTheory.IntCocycle.stdLat_free (g : ℕ) : Module.Free ℤ (stdLat g) := by sorry
