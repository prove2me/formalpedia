-- Prove2me | solution 1 for UpperTheory.represented_affine_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:33:59.566668+00:00
-- url     : https://prove2.me/submissions/48431b92-0faf-4c84-9e25-51da7f416ceb

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_32.hex_c0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedAffineBijective
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
private theorem specOf_appTop {B : Type} [CommRing B] {T : Scheme.{0}} (ψ : B →+* Γ(T, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ (specOf ψ).appTop = CommRingCat.ofHom ψ := by
  rw [specOf, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
private theorem specOf_injective {B : Type} [CommRing B] {T : Scheme.{0}} {ψ ψ' : B →+* Γ(T, ⊤)}
    (h : specOf ψ = specOf ψ') : ψ = ψ' := by
  have h1 := specOf_appTop ψ
  rw [h, specOf_appTop ψ'] at h1
  exact (congrArg CommRingCat.Hom.hom h1).symm
private theorem specOf_surjective {B : Type} [CommRing B] {T : Scheme.{0}}
    (g : T ⟶ Spec (CommRingCat.of B)) : ∃ ψ : B →+* Γ(T, ⊤), specOf ψ = g := by
  refine ⟨((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ g.appTop).hom, ?_⟩
  rw [specOf, CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
private theorem ringOf_injective {D : Type} [CommRing D] {N : ℕ} {A : Type} [CommRing A]
    {x y : (Aff D N).obj A} (h : ringOf x = ringOf y) : x = y := by
  refine Prod.ext (RingHom.ext fun c => ?_) (funext fun j => ?_)
  · simpa [ringOf] using congrArg (fun φ : MvPolynomial (Fin N) D →+* A => φ (MvPolynomial.C c)) h
  · simpa [ringOf] using congrArg (fun φ : MvPolynomial (Fin N) D →+* A => φ (MvPolynomial.X j)) h
private theorem ringOf_surjective {D : Type} [CommRing D] {N : ℕ} {A : Type} [CommRing A]
    (φ : MvPolynomial (Fin N) D →+* A) : ∃ x : (Aff D N).obj A, ringOf x = φ := by
  refine ⟨(φ.comp MvPolynomial.C, fun j => φ (MvPolynomial.X j)), ?_⟩
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_) <;> simp [ringOf]
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory
theorem _root_.solution :
    ∀ (D : Type) [CommRing D] (N : ℕ) (T : Scheme.{0}), Function.Bijective ((repA D N).app (op T)) := by
  intro D _ N T
  constructor
  · intro x y h
    exact ringOf_injective (specOf_injective (show specOf (ringOf x) = specOf (ringOf y) from h))
  · intro g
    obtain ⟨ψ, rfl⟩ := specOf_surjective g
    obtain ⟨x, rfl⟩ := ringOf_surjective ψ
    exact ⟨x, rfl⟩
end UpperTheory
