-- Prove2me | Theorems.hex_12.hex_16.Thm_GlobalTheory_Mean4O_isBd_of_isBdSec
-- name    : GlobalTheory.Mean4O.isBd_of_isBdSec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:42:18.584467+00:00
-- url     : https://prove2.me/theorems/1216ab8b-5787-586d-a76e-fd8996b6c83c
-- title:
--   Mean4 O: is Bd of is Bd Sec
-- statement:
--   The Mean4 O construction uses the is Bd of is Bd Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean#L192-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean#L192-L199

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.isBd_of_isBdSec (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om L : LocPot X) (s : X → X → ℂ)
    (hO : IsPotential A Om) (hP : IsPosPot A Om) (h : IsBdSec A Z r L s) : IsBd A Z r Om := by sorry
