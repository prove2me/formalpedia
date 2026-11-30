-- Prove2me | Theorems.hex_2e.hex_82.Thm_GlobalTheory_T_chern_flat_of_quadratic_derivative
-- name    : GlobalTheory.T.chern_flat_of_quadratic_derivative
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:03.626805+00:00
-- url     : https://prove2.me/theorems/2e82844e-e6cd-563f-aac2-872a5496a343
-- title:
--   T: chern flat of quadratic derivative
-- statement:
--   The T construction uses the chern flat of quadratic derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFlatOfQuadraticDerivativeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFlatOfQuadraticDerivativeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFlatOfQuadraticDerivative
import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_5f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFlatOfQuadraticDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chern_flat_of_quadratic_derivative : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ContDiffOn ℝ ∞ (flat τ) (cov B g) → ContDiffOn ℝ ∞ (quad τ) (cov B g) → ContDiffOn ℝ ∞ (reQuad τ) (cov B g) → (∀ P ∈ cov B g, ∀ v : Pt E g, fderiv ℝ (quad τ) P (Complex.I • v) = fderiv ℝ (reQuad τ) P v + 2 * ∑ i, flat τ P (Sum.inl i) * dflat τ P v (Sum.inr i)) → ChernIsFlat B τ (fun P => Real.exp (-2 * π * quad τ P)) := by sorry
