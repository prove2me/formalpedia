-- Prove2me | Theorems.hex_23.hex_29.Thm_GroundTheory_PAdicHodge_FrobeniusLift_phiSeq_sub_spreadSeq_le
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.phiSeq_sub_spreadSeq_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:14.343807+00:00
-- url     : https://prove2.me/theorems/2329fc1d-aed0-5bb4-b9df-95a56b95024f
-- title:
--   Frobenius Lift: phi Seq sub spread Seq le
-- statement:
--   The Frobenius Lift construction uses the phi Seq sub spread Seq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L646-L673
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L646-L673

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}

theorem GroundTheory.PAdicHodge.FrobeniusLift.phiSeq_sub_spreadSeq_le (h1 : F.r₀ ≤ ρ) (h2 : ρ < 1) {f : ℤ → K}
    (hf : ConvergesAt f (ρ ^ F.q)) (m : ℤ) :
    ‖F.phiSeq f m - F.spreadSeq f m‖ * ρ ^ m ≤ F.δ ρ * gaussNorm f (ρ ^ F.q) := by sorry
