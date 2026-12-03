-- Prove2me | Theorems.hex_05.hex_57.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_of_extNorm
-- name    : GroundTheory.PAdicHodge.TeichLift.tendsto_of_extNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:45:56.461222+00:00
-- url     : https://prove2.me/theorems/055719ac-a4dd-5c7b-b05e-adb3103d06b6
-- title:
--   Teich Lift: tendsto of ext Norm
-- statement:
--   The Teich Lift construction uses the tendsto of ext Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L760-L770
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L760-L770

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

theorem GroundTheory.PAdicHodge.TeichLift.tendsto_of_extNorm {z : ℕ → T.RobbaExt ρ0} {x : T.RobbaExt ρ0}
    (h : ∀ ρ, Tendsto (fun j => T.extNorm ρ0 ρ (x - z j)) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 x) := by sorry
