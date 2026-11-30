-- Prove2me | Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
-- name    : GroundTheory.PAdicHodge.TeichLift.ptEval_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:36:42.463844+00:00
-- url     : https://prove2.me/theorems/17ad8cef-21ac-5db4-903c-7e4a8317d917
-- title:
--   Teich Lift: pt Eval coe
-- statement:
--   The Teich Lift construction uses the pt Eval coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L689-L690
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L689-L690

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ ≤ ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.ptEval_coe (b : T.Econ ρ0) : T.ptEval hξ hr (b : T.RobbaExt ρ0) = T.ptEvalB hξ b := by sorry
