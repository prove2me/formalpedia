-- Prove2me | Theorems.hex_17.hex_ca.Thm_GlobalTheory_differentiableOn_det_of_entries_frameCoord
-- name    : GlobalTheory.differentiableOn_det_of_entries_frameCoord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:18.009432+00:00
-- url     : https://prove2.me/theorems/17ca0b1a-3226-4042-b815-9189d87bc18a
-- title:
--   Global Theory: differentiable On det of entries frame Coord
-- statement:
--   The Global Theory construction uses the differentiable On det of entries frame Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicPeriodMatrix.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicPeriodMatrix.lean#L6-L21

import Mathlib
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicPeriodMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory

theorem GlobalTheory.differentiableOn_det_of_entries_frameCoord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {g : ℕ} {U : Set X} (A : X → Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ a b, DifferentiableOn ℂ (fun s => A s a b) U) :
    DifferentiableOn ℂ (fun s => (A s).det) U := by sorry
