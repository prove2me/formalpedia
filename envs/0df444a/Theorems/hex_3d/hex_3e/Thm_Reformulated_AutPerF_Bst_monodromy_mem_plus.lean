-- Prove2me | Theorems.hex_3d.hex_3e.Thm_Reformulated_AutPerF_Bst_monodromy_mem_plus
-- name    : Reformulated.AutPerF.Bst.monodromy_mem_plus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:52.419772+00:00
-- url     : https://prove2.me/theorems/3d3e56d8-540b-591d-b66c-ceba67e2bfc5
-- title:
--   Bst: monodromy mem plus
-- statement:
--   The Bst construction uses the monodromy mem plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Topology.lean#L144-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Topology.lean#L144-L156

import Mathlib
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable (p : ℕ) [Fact p.Prime]
variable (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable {p R}
open Reformulated.AutPerF.Bst

theorem Reformulated.AutPerF.Bst.monodromy_mem_plus {x : Bst p R} (hx : x ∈ plus p R) : monodromy p R x ∈ plus p R := by sorry
