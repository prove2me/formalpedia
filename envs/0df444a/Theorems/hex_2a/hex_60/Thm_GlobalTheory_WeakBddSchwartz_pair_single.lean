-- Prove2me | Theorems.hex_2a.hex_60.Thm_GlobalTheory_WeakBddSchwartz_pair_single
-- name    : GlobalTheory.WeakBddSchwartz.pair_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:13:25.995223+00:00
-- url     : https://prove2.me/theorems/2a60f3ac-ac29-449a-bd86-b1268c2f2872
-- title:
--   Weak Bdd Schwartz: pair single
-- statement:
--   The Weak Bdd Schwartz construction uses the pair single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeaklyConvergentSchwartzBounded.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeaklyConvergentSchwartzBounded.lean#L43-L48

import Mathlib
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.WeakBddSchwartz
variable {ι : Type}

theorem GlobalTheory.WeakBddSchwartz.pair_single [DecidableEq ι] (a : ι → ℂ) (M : ℝ) (h : ∀ i, ‖a i‖ ≤ M) (i : ι) :
    pair a M h (lp.single 1 i 1) = a i := by sorry
