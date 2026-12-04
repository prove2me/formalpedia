-- Prove2me | solution 1 for GlobalTheory.CharFlag.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:42:16.566412+00:00
-- url     : https://prove2.me/submissions/d5119be7-f5fc-4fba-a7a1-2520ca99095f

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Theorems.hex_0b.hex_08.Thm_GlobalTheory_CharFlag_main_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
namespace GlobalTheory.CharFlag
theorem _root_.solution : ∀ (k Γ : Type) [Field k] [Group Γ] (n a t : ℕ) (r : Γ →* GL (Fin n) k) (ρ : Γ →* GL (Fin a) k) (ψ : Fin t → Γ →* kˣ), a + t = n → (∀ g, (r g : Matrix (Fin n) (Fin n) k).charpoly = (ρ g : Matrix (Fin a) (Fin a) k).charpoly * ∏ s, (Polynomial.X - Polynomial.C ((ψ s g : kˣ) : k))) → ∃ (R : ℕ) (V : Fin (R + 1) → Submodule k (Fin n → k)) (rs : Fin t → Fin R), V 0 = ⊥ ∧ V (Fin.last R) = ⊤ ∧ Monotone V ∧ (∀ g j x, x ∈ V j → (r g : Matrix (Fin n) (Fin n) k).mulVec x ∈ V j) ∧ Function.Injective rs ∧ ∀ s, ∃ x ∈ V (rs s).succ, x ∉ V (rs s).castSucc ∧ V (rs s).succ = V (rs s).castSucc ⊔ Submodule.span k {x} ∧ ∀ g, (r g : Matrix (Fin n) (Fin n) k).mulVec x - ((ψ s g : kˣ) : k) • x ∈ V (rs s).castSucc := by
  intro k Γ _ _ n a t r ρ ψ _ hc
  let π : Representation k Γ (Fin n → k) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] Module.End k (Fin n → k)).toAlgHom.toRingHom.toMonoidHom.comp
      ((Units.coeHom _).comp r)
  let α : Representation k Γ (Fin a → k) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin a) (Fin a) k ≃ₐ[k] Module.End k (Fin a → k)).toAlgHom.toRingHom.toMonoidHom.comp
      ((Units.coeHom _).comp ρ)
  have hπ : ∀ g, π g = Matrix.toLin' (r g : Matrix (Fin n) (Fin n) k) := fun g => rfl
  have hα : ∀ g, α g = Matrix.toLin' (ρ g : Matrix (Fin a) (Fin a) k) := fun g => rfl
  obtain ⟨R, W, rs, h0, h1, hm, hst, hinj, hstep⟩ := main_gen _ rfl π ψ α fun g => by
    rw [hπ, hα, Matrix.charpoly_toLin', Matrix.charpoly_toLin']
    exact hc g
  refine ⟨R, W, rs, h0, h1, hm, fun g j x hx => ?_, hinj, fun s => ?_⟩
  · have := hst g j x hx
    rwa [hπ, Matrix.toLin'_apply] at this
  · obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hstep s
    refine ⟨x, hx1, hx2, hx3, fun g => ?_⟩
    have := hx4 g
    rwa [hπ, Matrix.toLin'_apply] at this
end GlobalTheory.CharFlag
