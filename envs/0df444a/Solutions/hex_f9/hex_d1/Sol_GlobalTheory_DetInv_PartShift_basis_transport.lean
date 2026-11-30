-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.basis_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:28.084956+00:00
-- url     : https://prove2.me/submissions/127802f5-466c-429e-b110-d0dbaec38396

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}
namespace GlobalTheory.DetInv.PartShift
theorem _root_.solution (f : (Fin h → C) →ₗ[C] (Fin h' → C)) (g : (Fin h' → C) →ₗ[C] (Fin h → C))
    {S : Submodule O (Fin h → C)} {S' : Submodule O (Fin h' → C)}
    (h1 : ∀ x ∈ S, f x ∈ S' ∧ g (f x) = x) (h2 : ∀ y ∈ S', ∃ x ∈ S, f x = y)
    {n : ℕ} {x : Fin n → Fin h → C} (hx : IsBasisOf C S x) :
    IsBasisOf C S' (fun i => f (x i)) := by
  obtain ⟨hli, hsp⟩ := hx
  have hmem : ∀ i, x i ∈ S := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  constructor
  · refine LinearIndependent.of_comp g ?_
    have : (⇑g ∘ fun i => f (x i)) = x := funext fun i => (h1 _ (hmem i)).2
    rw [this]; exact hli
  · have : (Set.range fun i => f (x i)) = (f.restrictScalars O) '' Set.range x := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, hsp]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (h1 y hy).1
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := h2 y hy
      exact ⟨z, hz, rfl⟩
end GlobalTheory.DetInv.PartShift
