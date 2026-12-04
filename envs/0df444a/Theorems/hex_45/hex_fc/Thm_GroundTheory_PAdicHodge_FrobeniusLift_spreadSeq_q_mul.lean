-- Prove2me | Theorems.hex_45.hex_fc.Thm_GroundTheory_PAdicHodge_FrobeniusLift_spreadSeq_q_mul
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.spreadSeq_q_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:01:31.731395+00:00
-- url     : https://prove2.me/theorems/45fc5d23-d4ac-5e57-a476-f958f877d84a
-- title:
--   Frobenius Lift: spread Seq q mul
-- statement:
--   The Frobenius Lift construction uses the spread Seq q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L634-L639
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L634-L639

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

theorem GroundTheory.PAdicHodge.FrobeniusLift.spreadSeq_q_mul (f : ℤ → K) (n : ℤ) : F.spreadSeq f ((F.q : ℤ) * n) = F.σ (f n) := by sorry
