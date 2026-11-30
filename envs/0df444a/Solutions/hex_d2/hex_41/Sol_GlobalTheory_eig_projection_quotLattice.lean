-- Prove2me | solution 1 for GlobalTheory.eig_projection_quotLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:16.777853+00:00
-- url     : https://prove2.me/submissions/29fb5a57-99f6-47a8-8772-61b288aa3506

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_04.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionQuotientLattice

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
theorem _root_.solution (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C]
    (Λ : Type) [CommRing Λ] (h : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O)
    (hind : iSupIndep (fun σ : Λ →+* O => eig C ρ σ))
    (hspan : (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤) :
    ∃ π : (Fin h → C) →ₗ[C] eig C ρ τ, (∀ x : eig C ρ τ, π x = x) ∧
      (∀ (z : Fin h → C) (x : eig C ρ τ),
        (z - (x : Fin h → C) ∈ ⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ σ.1) ↔ x = π z) ∧
      quotLattice C ρ τ = Set.range (fun t : Fin h → O => π (fun i => algebraMap O C (t i))) := by
  set W : Submodule C (Fin h → C) := ⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ σ.1 with hW
  have hW' : W = ⨆ σ, ⨆ (_ : σ ≠ τ), eig C ρ σ := by
    rw [hW, iSup_subtype]
  have hc : IsCompl (eig C ρ τ) W := by
    constructor
    · rw [hW']; exact hind τ
    · rw [codisjoint_iff, hW', ← iSup_split_single (fun σ => eig C ρ σ) τ, hspan]
  set π := Submodule.projectionOnto (eig C ρ τ) W hc with hπ
  have key : ∀ (z : Fin h → C) (x : eig C ρ τ), (z - (x : Fin h → C) ∈ W) ↔ x = π z := by
    intro z x
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hc, map_sub,
      Submodule.projectionOnto_apply_left, sub_eq_zero, eq_comm]
  refine ⟨π, fun x => Submodule.projectionOnto_apply_left hc x, key, ?_⟩
  ext x
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, ((key _ x).1 ht).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, (key _ _).2 rfl⟩
end GlobalTheory
