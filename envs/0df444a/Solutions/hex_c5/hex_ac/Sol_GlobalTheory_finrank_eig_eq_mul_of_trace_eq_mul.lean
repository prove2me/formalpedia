-- Prove2me | solution 1 for GlobalTheory.finrank_eig_eq_mul_of_trace_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:13:24.385109+00:00
-- url     : https://prove2.me/submissions/b17ed1ec-9f32-4a9a-9da7-fef365bcf125

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_34.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsLinearlyIndependentStatement
import Definitions.hex_29.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqSumEigenMultiplicitiesStatement
import Definitions.hex_5d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenDecompositionTraceMultiple
import Theorems.hex_94.hex_8b.Thm_GlobalTheory_T_ring_homs_linearly_independent
import Theorems.hex_0b.hex_02.Thm_GlobalTheory_T_trace_eq_sum_eigen_multiplicities


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (C : Type) [Field C] [CharZero C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ]
      (h h' m : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O) (ρ' : Λ → Matrix (Fin h') (Fin h') O),
      Function.Injective (algebraMap O C) → iSupIndep (fun σ : Λ →+* O => eig C ρ σ) →
      (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → iSupIndep (fun σ : Λ →+* O => eig C ρ' σ) →
      (⨆ σ : Λ →+* O, eig C ρ' σ) = ⊤ → (∀ a, (ρ a).trace = (m : O) * (ρ' a).trace) →
      ∀ τ : Λ →+* O, Module.finrank C (eig C ρ τ) = m * Module.finrank C (eig C ρ' τ) := by
  intro C _ _ O _ _ Λ _ h h' m ρ ρ' hinj hind htop hind' htop' htr τ
  obtain ⟨hf, hsum⟩ := GlobalTheory.T.trace_eq_sum_eigen_multiplicities C O Λ h ρ hind htop
  obtain ⟨hf', hsum'⟩ := GlobalTheory.T.trace_eq_sum_eigen_multiplicities C O Λ h' ρ' hind' htop'
  classical
  let S : Finset (Λ →+* O) := insert τ (hf.toFinset ∪ hf'.toFinset)
  have hS : ∀ σ, eig C ρ σ ≠ ⊥ → σ ∈ S := fun σ hσ =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (hf.mem_toFinset.2 hσ))
  have hS' : ∀ σ, eig C ρ' σ ≠ ⊥ → σ ∈ S := fun σ hσ =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (hf'.mem_toFinset.2 hσ))
  let c : (Λ →+* O) → C := fun σ =>
    (Module.finrank C (eig C ρ σ) : C) - (m : C) * (Module.finrank C (eig C ρ' σ) : C)
  have key : ∀ a : Λ, ∑ σ ∈ S, c σ * algebraMap O C (σ a) = 0 := by
    intro a
    have e1 := hsum S hS a
    have e2 := hsum' S hS' a
    simp only [c, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← e1, ← e2, htr a, map_mul, map_natCast, sub_self]
  have hc := GlobalTheory.T.ring_homs_linearly_independent C O Λ hinj S c key τ (Finset.mem_insert_self _ _)
  have : (Module.finrank C (eig C ρ τ) : C) = (m : C) * (Module.finrank C (eig C ρ' τ) : C) :=
    sub_eq_zero.1 hc
  exact_mod_cast this
end GlobalTheory
