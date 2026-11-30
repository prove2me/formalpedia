-- Prove2me | Theorems.hex_3a.hex_39.Thm_GlobalTheory_T_nabla_piece_smooth
-- name    : GlobalTheory.T.nabla_piece_smooth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:58.066385+00:00
-- url     : https://prove2.me/theorems/3a391cd4-9992-4461-8d9a-c8b511c3d6b3
-- title:
--   T: nabla piece smooth
-- statement:
--   The T construction uses the nabla piece smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaPieceSmoothStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaPieceSmoothStatement.lean#L9-L10

import Mathlib
import Definitions.hex_bc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmooth
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_fd.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmoothStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nabla_piece_smooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ∀ (i : Fin n) (v : E), ContDiffOn ℝ ∞ (fun Q => nabPiece τ h s Q i v) (cov B g) := by sorry
