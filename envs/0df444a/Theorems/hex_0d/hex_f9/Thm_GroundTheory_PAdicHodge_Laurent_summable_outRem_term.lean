-- Prove2me | Theorems.hex_0d.hex_f9.Thm_GroundTheory_PAdicHodge_Laurent_summable_outRem_term
-- name    : GroundTheory.PAdicHodge.Laurent.summable_outRem_term
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:16.862557+00:00
-- url     : https://prove2.me/theorems/0df92b38-9b39-4ffa-ac27-49b8593d0d28
-- title:
--   Laurent: summable out Rem term
-- statement:
--   The Laurent construction uses the summable out Rem term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L307-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L307-L314

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
variable {h : ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.summable_outRem_term (hτ : 0 < τ) (hPH : P H ≠ 0)
    (hout : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P H‖ * τ ^ H) (hh : ConvergesAt h τ) (j : ℤ) :
    Summable fun k : ℕ => h (H + k) * (outDiv P H k).2 j := by sorry
