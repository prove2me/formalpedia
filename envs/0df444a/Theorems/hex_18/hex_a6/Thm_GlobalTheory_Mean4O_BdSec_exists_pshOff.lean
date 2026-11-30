-- Prove2me | Theorems.hex_18.hex_a6.Thm_GlobalTheory_Mean4O_BdSec_exists_pshOff
-- name    : GlobalTheory.Mean4O.BdSec.exists_pshOff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:41:31.5835+00:00
-- url     : https://prove2.me/theorems/18a6b99e-45e1-53aa-a273-2b1d12d57f56
-- title:
--   Bd Sec: exists psh Off
-- statement:
--   The Bd Sec construction uses the exists psh Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean#L154-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean#L154-L188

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
open GlobalTheory.Mean4O.BdSec
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
variable {r : X → ℝ}

theorem GlobalTheory.Mean4O.BdSec.exists_pshOff [CompactSpace X] [T2Space X] {Om : LocPot X} (hO : IsPotential A Om) (hP : IsPosPot A Om)
    (hL : IsPotential A L) (hS : IsSection A L s) (hr : ∀ x, x ∉ bdry s → r x = rW L s x) :
    ∃ c : ℝ, 0 < c ∧ PshOff A (bdry s) (Om + LocPot.ofFun fun x => -c * r x) := by sorry
