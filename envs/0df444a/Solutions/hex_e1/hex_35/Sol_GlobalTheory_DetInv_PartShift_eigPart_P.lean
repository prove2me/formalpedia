-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.eigPart_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:18:11.105852+00:00
-- url     : https://prove2.me/submissions/00f272d6-d947-4cc8-aa14-abd4216284bf

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
import Theorems.hex_d5.hex_44.Thm_GlobalTheory_DetInv_PartShift_eig_P
import Theorems.hex_ba.hex_4c.Thm_GlobalTheory_DetInv_PartShift_pi_e
import Theorems.hex_32.hex_6b.Thm_GlobalTheory_DetInv_PartShift_toLin_incl
import Theorems.hex_85.hex_09.Thm_GlobalTheory_DetInv_PartShift_sup_P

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
theorem _root_.solution (hPI : P * I = 1) (hIP : I * P = ρ e) (hact : ∀ x, ρ' (π x) = P * ρ x * I)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {1 - e})
    (hinj : Function.Injective (algebraMap O C)) (he2 : IsIdempotentElem e) (τ : Λ →+* O)
    {L : Submodule O (Fin h → O)} {L' : Submodule O (Fin h' → O)} (hL : ∀ t ∈ L, P *ᵥ t ∈ L')
    {y : Fin h → C} (hy : y ∈ eigPart C ρ (τ.comp π) L) :
    Matrix.toLin' (P.map (algebraMap O C)) y ∈ eigPart C ρ' τ L' := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨eig_P C hIP hact hπ (pi_e hker) τ h1, ?_⟩
  obtain ⟨a, ⟨t, ht, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 h2
  rw [map_add, toLin_incl]
  exact Submodule.add_mem_sup ⟨_, hL t ht, rfl⟩ (sup_P C hPI hIP hact hπ hker hinj he2 τ hb)
end GlobalTheory.DetInv.PartShift
