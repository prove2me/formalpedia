-- Prove2me | Theorems.hex_34.hex_3f.Thm_GlobalTheory_PosDom_two_le_top
-- name    : GlobalTheory.PosDom.two_le_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:59:29.11736+00:00
-- url     : https://prove2.me/theorems/343f1180-436e-4324-9574-e0f85682eea9
-- title:
--   Pos Dom: two le top
-- statement:
--   The Pos Dom construction uses the two le top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean#L14-L14

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.PosDom.two_le_top : (2 : WithTop ℕ∞) ≤ ∞ := by sorry
