-- Prove2me | Theorems.hex_41.hex_96.Thm_GroundTheory_PAdicHodge_FrobeniusLift_lowIndex_phiSeq
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.lowIndex_phiSeq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:14.380162+00:00
-- url     : https://prove2.me/theorems/419621d5-6627-51a1-b146-220799341b7f
-- title:
--   Frobenius Lift: low Index phi Seq
-- statement:
--   The Frobenius Lift construction uses the low Index phi Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L751-L765
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L751-L765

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

theorem GroundTheory.PAdicHodge.FrobeniusLift.lowIndex_phiSeq (h1 : F.r₀ ≤ ρ) (h2 : ρ < 1) {f : ℤ → K}
    (hf : ConvergesAt f (ρ ^ F.q)) (hφ : ConvergesAt (F.phiSeq f) ρ) (hf0 : f ≠ 0) :
    lowIndex (F.phiSeq f) ρ = (F.q : ℤ) * lowIndex f (ρ ^ F.q) := by sorry
