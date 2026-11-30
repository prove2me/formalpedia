-- Prove2me | Theorems.hex_2d.hex_76.Thm_GlobalTheory_T_potential_mixed_derivative
-- name    : GlobalTheory.T.potential_mixed_derivative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:31:27.449142+00:00
-- url     : https://prove2.me/theorems/2d767247-f0d9-4ac7-b6b7-c6616d5295c1
-- title:
--   T: potential mixed derivative
-- statement:
--   The T construction uses the potential mixed derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialMixedDerivativeStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialMixedDerivativeStatement.lean#L9-L16

import Mathlib
import Definitions.hex_cd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivative
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.potential_mixed_derivative : ∀ {g : ℕ} (ψ : (Fin g → ℂ) → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (Ω : (Fin g → ℂ) → (Fin g → ℂ) → ℝ) (z : Fin g → ℂ)
    (hΩ : ∀ v w, fderiv ℝ (fun z' => fderiv ℝ ψ z' (Complex.I • w)) z v -
      fderiv ℝ (fun z' => fderiv ℝ ψ z' (Complex.I • v)) z w = 4 * π * Ω v w)
    (a c : Fin g),
    d10 (fun z' => d01 (fun z'' => (ψ z'' : ℂ)) z' (ev c)) z (ev a) =
      -(π : ℂ) * Ω (ev a) (Complex.I • ev c) + (π : ℂ) * Complex.I * Ω (ev a) (ev c) := by sorry
