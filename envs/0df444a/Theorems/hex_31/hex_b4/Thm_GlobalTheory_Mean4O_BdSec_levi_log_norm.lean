-- Prove2me | Theorems.hex_31.hex_b4.Thm_GlobalTheory_Mean4O_BdSec_levi_log_norm
-- name    : GlobalTheory.Mean4O.BdSec.levi_log_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:41:31.598132+00:00
-- url     : https://prove2.me/theorems/31b4ee8c-10fe-592d-80f4-fe52b89c1b44
-- title:
--   Bd Sec: levi log norm
-- statement:
--   The Bd Sec construction uses the levi log norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean#L19-L26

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

theorem GlobalTheory.Mean4O.BdSec.levi_log_norm {G : (Fin e → ℂ) → ℂ} {z : Fin e → ℂ} (hG : AnalyticAt ℂ G z) (h0 : G z ≠ 0)
    (w : Fin e → ℂ) : levi (fun y => Real.log ‖G y‖) z w = 0 := by sorry
