-- Prove2me | Theorems.hex_05.hex_f8.Thm_GlobalTheory_SuperconnSmooth_fderiv_per
-- name    : GlobalTheory.SuperconnSmooth.fderiv_per
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:03.672994+00:00
-- url     : https://prove2.me/theorems/05f8f0d3-2699-4321-b8a2-6335be98e0e7
-- title:
--   Superconn Smooth: fderiv per
-- statement:
--   The Superconn Smooth construction uses the fderiv per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L87-L98

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
omit [FiniteDimensional ℂ E]

theorem GlobalTheory.SuperconnSmooth.fderiv_per (hτ : IsPeriodMap B τ) {b : E} (hb : b ∈ B) (y : Fl g) (v : E) (k : Fin g) :
    fderiv ℂ (fun b => per (τ b) y) b v k =
      ∑ i, (y (Sum.inl i) : ℂ) * fderiv ℂ (fun b => τ b i k) b v := by sorry
