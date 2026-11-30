-- Prove2me | Theorems.hex_18.hex_f0.Thm_P2M_GlobalTheory_T_twistedIntertwiner_decomp_of_quadraticKernel__c3b6e44b10fa
-- name    : P2M_GlobalTheory_T_twistedIntertwiner_decomp_of_quadraticKernel__c3b6e44b10fa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:16:53.358428+00:00
-- url     : https://prove2.me/theorems/18f0e460-7576-4b23-a9bc-95ff5528b243
-- title:
--   P2 M Global Theory T twisted Intertwiner decomp of quadratic Kernel  c3b6e44b10fa: P2 M Global Theory T twisted Intertwiner decomp of quadratic Kernel  c3b6e44b10fa
-- statement:
--   The P2 M Global Theory T twisted Intertwiner decomp of quadratic Kernel  c3b6e44b10fa construction uses the P2 M Global Theory T twisted Intertwiner decomp of quadratic Kernel  c3b6e44b10fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedIntertwinerDecompOfQuadraticKernelStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedIntertwinerDecompOfQuadraticKernelStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ae.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedIntertwinerDecompOfQuadraticKernel
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_aa.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedIntertwinerDecompOfQuadraticKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_twistedIntertwiner_decomp_of_quadraticKernel__c3b6e44b10fa : ∀ (Γ k : Type) [Group Γ] [Field k] [CharZero k] (n : ℕ) (σ σ' : Γ →* GL (Fin n) k) (S : Subgroup Γ) (χ η : Γ →* ℤˣ) (X : Matrix (Fin n) (Fin n) k), (∀ g ∈ S, η g = 1 → ((σ' g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X = ((χ g : ℤ) : k) • (X * ((σ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))) → ∃ X₁ X₂ : Matrix (Fin n) (Fin n) k, X = X₁ + X₂ ∧ (∀ g ∈ S, ((σ' g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X₁ = ((χ g : ℤ) : k) • (X₁ * ((σ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))) ∧ (∀ g ∈ S, ((σ' g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X₂ = (((χ * η) g : ℤ) : k) • (X₂ * ((σ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))) := by sorry

alias «GlobalTheory».«T».«twistedIntertwiner_decomp_of_quadraticKernel'» := P2M_GlobalTheory_T_twistedIntertwiner_decomp_of_quadraticKernel__c3b6e44b10fa
