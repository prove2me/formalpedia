-- Prove2me | Theorems.hex_41.hex_d4.Thm_GlobalTheory_T_superconn_square_period_function
-- name    : GlobalTheory.T.superconn_square_period_function
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:59.93672+00:00
-- url     : https://prove2.me/theorems/41d4f255-7daf-50cc-ae5c-a39eac0074cb
-- title:
--   T: superconn square period function
-- statement:
--   The T construction uses the superconn square period function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnSquarePeriodFunctionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnSquarePeriodFunctionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunction
import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_8f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunctionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.superconn_square_period_function : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ {h : Pt E g → ℝ}, ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ∀ (β : Fin n → E) (u : ℝ) {ψ : E → Fin g → ℂ}, ContDiffOn ℝ ∞ ψ B → ∀ {b : E}, b ∈ B → ∀ {f : (Fin g → ℂ) → Ext (n + n + g)}, ContDiff ℝ ∞ f → ∀ (z : Fin g → ℂ), superconn τ h β u (superconn τ h β u fun P => f (P.2 + ψ P.1)) (b, z) = superconn τ h β u (superconn τ h β u fun P => f (P.2 + ψ b)) (b, z) := by sorry
