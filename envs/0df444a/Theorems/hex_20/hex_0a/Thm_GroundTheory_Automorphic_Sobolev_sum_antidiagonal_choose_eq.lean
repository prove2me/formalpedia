-- Prove2me | Theorems.hex_20.hex_0a.Thm_GroundTheory_Automorphic_Sobolev_sum_antidiagonal_choose_eq
-- name    : GroundTheory.Automorphic.Sobolev.sum_antidiagonal_choose_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:29:01.463746+00:00
-- url     : https://prove2.me/theorems/200a40a4-5ece-4ff8-ba60-075f4144ab6a
-- title:
--   Sobolev: sum antidiagonal choose eq
-- statement:
--   The Sobolev construction uses the sum antidiagonal choose eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L567-L570
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L567-L570

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.sum_antidiagonal_choose_eq (j : ℕ) :
    ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) = 2 ^ j := by sorry
