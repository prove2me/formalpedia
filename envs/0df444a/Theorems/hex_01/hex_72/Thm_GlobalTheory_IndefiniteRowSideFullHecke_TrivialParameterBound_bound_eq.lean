-- Prove2me | Theorems.hex_01.hex_72.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TrivialParameterBound_bound_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.bound_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:01:23.254377+00:00
-- url     : https://prove2.me/theorems/01721d05-0bec-57e8-b88e-0a485e346e92
-- title:
--   Trivial Parameter Bound: bound eq
-- statement:
--   The Trivial Parameter Bound construction uses the bound eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TrivialParameterBound.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TrivialParameterBound.lean#L25-L29

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound
open Formalism.UG GlobalTheory.PRep GlobalTheory.LGrp GlobalTheory.LFun

theorem GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.bound_eq (q n : ℕ) : ((q : ℝ) ^ 2) ^ (((n : ℝ) - 1) / 2) = (q : ℝ) ^ ((n : ℝ) - 1) := by sorry
