-- Prove2me | solution 1 for GlobalTheory.LevSplit.stab_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:56:53.498452+00:00
-- url     : https://prove2.me/submissions/e6117894-22d3-4631-b6b3-48683df23cde

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.LevSplit
theorem _root_.solution {R T : Type} [CommRing R] [CommRing T] {n : ℕ} (ψ : R →+* T) (hψ : Function.Surjective ψ)
    (A : Set (Fin n → R)) (B : Set (Fin n → T)) (hAB : ∀ y, y ∈ A ↔ (fun i => ψ (y i)) ∈ B) (x : GL (Fin n) R) :
    (∀ y, y ∈ A ↔ x.1 *ᵥ y ∈ A) ↔
      (∀ y ∈ B, (Formalism.UG.bc ψ x).1 *ᵥ y ∈ B) ∧ ∀ y ∈ B, ((Formalism.UG.bc ψ x)⁻¹).1 *ᵥ y ∈ B := by
  have e : ∀ (x : GL (Fin n) R) (y : Fin n → R),
      (fun i => ψ ((x.1 *ᵥ y) i)) = (Formalism.UG.bc ψ x).1 *ᵥ fun i => ψ (y i) := fun x y =>
    funext fun i => RingHom.map_mulVec ψ x.1 y i
  have s : ∀ z : Fin n → T, ∃ y : Fin n → R, z = fun i => ψ (y i) := fun z => by
    choose y hy using fun i => hψ (z i)
    exact ⟨y, funext fun i => (hy i).symm⟩
  constructor
  · intro h
    constructor
    · intro z hz
      obtain ⟨y, rfl⟩ := s z
      rw [← e, ← hAB, ← h, hAB]; exact hz
    · intro z hz
      obtain ⟨y, rfl⟩ := s z
      rw [← map_inv, ← e, ← hAB, h, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, hAB]; exact hz
  · rintro ⟨h1, h2⟩ y
    rw [hAB, hAB, e]
    refine ⟨h1 _, fun h => ?_⟩
    have := h2 _ h
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
end GlobalTheory.LevSplit
