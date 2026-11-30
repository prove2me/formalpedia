-- Prove2me | Theorems.hex_0d.hex_d7.Thm_GroundTheory_PAdicHodge_TeichLift_cauchySeq_of_extNorm
-- name    : GroundTheory.PAdicHodge.TeichLift.cauchySeq_of_extNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:34:58.766934+00:00
-- url     : https://prove2.me/theorems/0dd7a665-46c3-44e8-9e0b-5b3854ff822e
-- title:
--   Teich Lift: cauchy Seq of ext Norm
-- statement:
--   The Teich Lift construction uses the cauchy Seq of ext Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L772-L784
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L772-L784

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

theorem GroundTheory.PAdicHodge.TeichLift.cauchySeq_of_extNorm {z : ℕ → T.RobbaExt ρ0}
    (h : ∀ ρ ε, 0 < ε → ∃ J, ∀ j ≥ J, ∀ k ≥ J, T.extNorm ρ0 ρ (z j - z k) < ε) :
    CauchySeq z := by sorry
