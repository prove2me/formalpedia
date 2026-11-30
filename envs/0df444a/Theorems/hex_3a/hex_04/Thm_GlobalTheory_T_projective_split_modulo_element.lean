-- Prove2me | Theorems.hex_3a.hex_04.Thm_GlobalTheory_T_projective_split_modulo_element
-- name    : GlobalTheory.T.projective_split_modulo_element
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:18:08.198201+00:00
-- url     : https://prove2.me/theorems/3a045d95-cded-57cf-b56f-a75b19da1cca
-- title:
--   T: projective split modulo element
-- statement:
--   The T construction uses the projective split modulo element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProjectiveSplitModuloElementStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProjectiveSplitModuloElementStatement.lean#L6-L7

import Mathlib
import Definitions.hex_48.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectiveSplitModuloElement
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_16.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectiveSplitModuloElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.projective_split_modulo_element : ∀ (A : Type) [CommRing A] [IsDomain A] (P₁ P₂ : Type) [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁] [AddCommGroup P₂] [Module A P₂] [Module.Finite A P₂] [Module.Projective A P₂] (N : ℕ) (a : A) (i : P₁ →ₗ[A] (Fin N → A)) (r : (Fin N → A) →ₗ[A] P₁) (q : (Fin N → A) →ₗ[A] P₂), Module.finrank A P₁ + Module.finrank A P₂ = N → (∀ w, ∃ w', r (i w) = w + a • w') → (∀ y, ∃ x y', y = q x + a • y') → (∀ w, ∃ y, q (i w) = a • y) → ∀ x, (∃ y, q x = a • y) → ∃ w x', x = i w + a • x' := by sorry
