-- Prove2me | Theorems.hex_44.hex_f7.Thm_GlobalTheory_LKDef_HeckeTraceExample_regIrr_of_n_one
-- name    : GlobalTheory.LKDef.HeckeTraceExample.regIrr_of_n_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:09:20.126752+00:00
-- url     : https://prove2.me/theorems/44f78d62-c1ed-5060-93a5-2406ce90dc86
-- title:
--   Hecke Trace Example: reg Irr of n one
-- statement:
--   The Hecke Trace Example construction uses the reg Irr of n one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/TraceDefinitePairsEqAutomorphicTrace.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/TraceDefinitePairsEqAutomorphicTrace.lean#L108-L114

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKDef.HeckeTraceExample
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example GlobalTheory.LKDef.Example

theorem GlobalTheory.LKDef.HeckeTraceExample.regIrr_of_n_one (G : HTGroup p) (hn : G.n = 1) (x : G.C) : RegIrr G x := by sorry
