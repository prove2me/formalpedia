-- Prove2me | Theorems.hex_3a.hex_77.Thm_GlobalTheory_unitary_invariant_hermitian_form_symm_eq_smul_trace
-- name    : GlobalTheory.unitary_invariant_hermitian_form_symm_eq_smul_trace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:38.825007+00:00
-- url     : https://prove2.me/theorems/3a772f54-c303-4239-830e-a8730ef8970d
-- title:
--   Global Theory: unitary invariant hermitian form symm eq smul trace
-- statement:
--   The Global Theory construction uses the unitary invariant hermitian form symm eq smul trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L220-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L220-L269

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open SymSqForm

theorem GlobalTheory.unitary_invariant_hermitian_form_symm_eq_smul_trace :
    ∀ (g : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ → ℂ),
      (∀ (a : ℂ) Z Z' W, h (a • Z + Z') W = a * h Z W + h Z' W) →
      (∀ Z W, h W Z = star (h Z W)) →
      (∀ (k : Matrix.unitaryGroup (Fin g) ℂ) Z W, Z.IsSymm → W.IsSymm →
        h (k.1 * Z * k.1ᵀ) (k.1 * W * k.1ᵀ) = h Z W) →
      ∃ c : ℝ, ∀ Z W, Z.IsSymm → W.IsSymm → h Z W = c * (Z * Wᴴ).trace := by sorry
