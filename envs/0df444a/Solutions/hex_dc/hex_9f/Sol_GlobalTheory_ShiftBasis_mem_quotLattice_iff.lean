-- Prove2me | solution 1 for GlobalTheory.ShiftBasis.mem_quotLattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:09.36326+00:00
-- url     : https://prove2.me/submissions/eee4912a-49c0-4c38-b84f-e5ddf3f8dc5f

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ShiftBasis
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C] {Λ : Type} [CommRing Λ] {h : ℕ}
namespace GlobalTheory.ShiftBasis
theorem _root_.solution (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O) (z : eig C ρ τ) :
    z ∈ quotLattice C ρ τ ↔ (z : Fin h → C) ∈ eigPart C ρ τ ⊤ := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨z.2, ?_⟩
    refine Submodule.mem_sup.2 ⟨incl C h t, Submodule.mem_map_of_mem Submodule.mem_top,
      -((fun i => algebraMap O C (t i)) - (z : Fin h → C)), ?_, ?_⟩
    · exact (Submodule.restrictScalars_mem _ _ _).2 (Submodule.neg_mem _ ht)
    · ext i; simp [incl]
  · rintro ⟨-, hz⟩
    obtain ⟨y, hy, u, hu, hyu⟩ := Submodule.mem_sup.1 hz
    obtain ⟨t, -, rfl⟩ := Submodule.mem_map.1 hy
    refine ⟨t, ?_⟩
    have : (fun i => algebraMap O C (t i)) - (z : Fin h → C) = -u := by
      rw [← hyu]; ext i; simp [incl]
    rw [this]
    exact Submodule.neg_mem _ ((Submodule.restrictScalars_mem _ _ _).1 hu)
end GlobalTheory.ShiftBasis
