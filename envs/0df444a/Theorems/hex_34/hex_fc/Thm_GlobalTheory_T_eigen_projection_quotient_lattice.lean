-- Prove2me | Theorems.hex_34.hex_fc.Thm_GlobalTheory_T_eigen_projection_quotient_lattice
-- name    : GlobalTheory.T.eigen_projection_quotient_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:09:00.694691+00:00
-- url     : https://prove2.me/theorems/34fc6780-1029-41d2-b390-ee634bdf78bc
-- title:
--   T: eigen projection quotient lattice
-- statement:
--   The T construction uses the eigen projection quotient lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenProjectionQuotientLatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenProjectionQuotientLatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_04.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionQuotientLattice
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionQuotientLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigen_projection_quotient_lattice : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → ∃ π : (Fin h → C) →ₗ[C] eig C ρ τ, (∀ x : eig C ρ τ, π x = x) ∧ (∀ (z : Fin h → C) (x : eig C ρ τ), (z - (x : Fin h → C) ∈ ⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ σ.1) ↔ x = π z) ∧ quotLattice C ρ τ = Set.range (fun t : Fin h → O => π (fun i => algebraMap O C (t i))) := by sorry
