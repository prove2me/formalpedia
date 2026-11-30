-- Prove2me | Theorems.hex_3a.hex_72.Thm_GlobalTheory_T_polarization_symmetric_form_identity
-- name    : GlobalTheory.T.polarization_symmetric_form_identity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:46.656968+00:00
-- url     : https://prove2.me/theorems/3a727513-37cb-44dc-b72b-b1f370eb091a
-- title:
--   T: polarization symmetric form identity
-- statement:
--   The T construction uses the polarization symmetric form identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationSymmetricFormIdentityStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationSymmetricFormIdentityStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationSymmetricFormIdentity
import Mathlib
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationSymmetricFormIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polarization_symmetric_form_identity : ∀ {V J : Type} [AddCommGroup V] [Module ℝ V] (e : ℕ) (Ψ : MvPolynomial J ℝ →ₗ[ℝ] ℝ) (x ℓ : MvPolynomial J ℝ) (num : MultilinearMap ℝ (fun _ : Fin (e + 1) => V) ℝ), (∀ (v : Fin (e + 1) → V) (ρ : Equiv.Perm (Fin (e + 1))), num (v ∘ ρ) = num v) → ∀ (ν : ℝ) (w a : V), (∀ t : ℤ, Ψ ((MvPolynomial.C (t : ℝ) * x + ℓ) ^ (e + 1)) = ν * num (fun _ => w + (t : ℝ) • a)) → Ψ (x * ℓ ^ e) = ν * num (Fin.cons a fun _ => w) := by sorry
