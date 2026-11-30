-- Prove2me | Theorems.hex_29.hex_d1.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_imPart_inv
-- name    : GlobalTheory.SuperconnSmooth.contDiffOn_imPart_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:21:09.778216+00:00
-- url     : https://prove2.me/theorems/29d1c513-6a1d-4fb7-a3ea-6dfbf7f687eb
-- title:
--   Superconn Smooth: cont Diff On im Part inv
-- statement:
--   The Superconn Smooth construction uses the cont Diff On im Part inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L77-L84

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

theorem GlobalTheory.SuperconnSmooth.contDiffOn_imPart_inv (hτ : IsPeriodMap B τ) (i j : Fin g) :
    ContDiffOn ℝ ∞ (fun b => (imPart τ b)⁻¹ i j) B := by sorry
