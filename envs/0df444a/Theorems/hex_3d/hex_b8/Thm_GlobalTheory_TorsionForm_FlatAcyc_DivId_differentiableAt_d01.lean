-- Prove2me | Theorems.hex_3d.hex_b8.Thm_GlobalTheory_TorsionForm_FlatAcyc_DivId_differentiableAt_d01
-- name    : GlobalTheory.TorsionForm.FlatAcyc.DivId.differentiableAt_d01
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:33:40.1529+00:00
-- url     : https://prove2.me/theorems/3db8de4c-b98e-40c1-9a5c-05818ebd7030
-- title:
--   Div Id: differentiable At d01
-- statement:
--   The Div Id construction uses the differentiable At d01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10OfRealEqMulLog.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10OfRealEqMulLog.lean#L36-L42

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DivId

theorem GlobalTheory.TorsionForm.FlatAcyc.DivId.differentiableAt_d01 {g : ℕ} {u : (Fin g → ℂ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (v z : Fin g → ℂ) : DifferentiableAt ℝ (fun z' => d01 u z' v) z := by sorry
