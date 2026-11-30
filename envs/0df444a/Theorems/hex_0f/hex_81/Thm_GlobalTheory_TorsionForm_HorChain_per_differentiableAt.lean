-- Prove2me | Theorems.hex_0f.hex_81.Thm_GlobalTheory_TorsionForm_HorChain_per_differentiableAt
-- name    : GlobalTheory.TorsionForm.HorChain.per_differentiableAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:31.301803+00:00
-- url     : https://prove2.me/theorems/0f814cb8-7550-5785-9b8c-34b01d2df6a8
-- title:
--   Hor Chain: per differentiable At
-- statement:
--   The Hor Chain construction uses the per differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalLiftPullback.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalLiftPullback.lean#L9-L19

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.HorChain

theorem GlobalTheory.TorsionForm.HorChain.per_differentiableAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (x : Fl g) (b : E)
    (hτ : ∀ i j, DifferentiableAt ℂ (fun b => τ b i j) b) :
    DifferentiableAt ℂ (fun b => per (τ b) x) b := by sorry
