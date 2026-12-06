-- Prove2me | solution 1 for GlobalTheory.T.closed_system_restriction_subobject
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:38:54.803386+00:00
-- url     : https://prove2.me/submissions/8c63d375-c439-44ea-9e2b-48ed200ca08b

import Mathlib
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobjectStatement
import Theorems.hex_f3.hex_e2.Thm_GlobalTheory_CompanionTheory_GE_ImageOpen_isQuasicoherent_image
import Theorems.hex_02.hex_09.Thm_GlobalTheory_CompanionTheory_GE_ImageOpen_isQuasicoherent_powSub
import Theorems.hex_ad.hex_97.Thm_GlobalTheory_CompanionTheory_GE_ImageOpen_secs_image
import Theorems.hex_ed.hex_2a.Thm_GlobalTheory_CompanionTheory_GE_ImageOpen_toFunctions_open
import Theorems.hex_78.hex_91.Thm_GlobalTheory_CompanionTheory_GE_SupSecs_sumMap_app
import Theorems.hex_17.hex_43.Thm_GlobalTheory_CompanionTheory_GE_SupSecs_sumMap_app_add
import Theorems.hex_ab.hex_7a.Thm_GlobalTheory_CompanionTheory_GE_SupSecs_sup_eq_imageSubobject
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_CompanionTheory_GE_le_iff_secs_subset
import Theorems.hex_eb.hex_0f.Thm_GlobalTheory_CompanionTheory_GE_secs_powSub
import Theorems.hex_98.hex_29.Thm_GlobalTheory_QCoh_app_surjective_of_epi_of_isAffineOpen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE.ImageOpen
lemma map_mem_secs_powSub {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {X : Scheme.{0}} [X.Over (Spec (.of A))] (O : X.Opens) :
    letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩
    ∀ {P : X.Modules} {E : (O : Scheme.{0}).Modules}, P.IsQuasicoherent → E.IsQuasicoherent →
      ∀ (f : P.restrict O.ι ⟶ E) (n : ℕ) (U : (O : Scheme.{0}).Opens), IsAffineOpen U →
      ∀ x : Γ(P, O.ι ''ᵁ U), x ∈ secs (powSub I P n) (O.ι ''ᵁ U) →
        f.app U ((P.restrictAppIso O.ι U).inv x) ∈ secs (powSub I E n) U := by
  letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩
  intro P E hP hE f n U hU x hx
  have hU' : IsAffineOpen (O.ι ''ᵁ U) := hU.image_of_isOpenImmersion O.ι
  rw [secs_powSub I P hP n _ hU'] at hx
  rw [secs_powSub I E hE n U hU]
  have hmul : ∀ (a : Γ(X, O.ι ''ᵁ U)) (m : Γ(P, O.ι ''ᵁ U)),
      f.app U ((P.restrictAppIso O.ι U).inv (a • m)) =
        (O.ι.appIso U).hom a • f.app U ((P.restrictAppIso O.ι U).inv m) := by
    intro a m
    rw [Scheme.Modules.smul_restrictAppIso_inv_apply, Scheme.Modules.Hom.app_smul]
  have hJ : ∀ a ∈ Ideal.map (toFunctions (A := A) (O.ι ''ᵁ U)) (I ^ n),
      (O.ι.appIso U).hom a ∈ Ideal.map (toFunctions (A := A) U) (I ^ n) := by
    intro a ha
    have := Ideal.mem_map_of_mem (O.ι.appIso U).hom.hom ha
    rw [Ideal.map_map] at this
    convert this using 2
    ext r
    exact (toFunctions_open O U r).symm
  change x ∈ (Ideal.map (toFunctions (A := A) (O.ι ''ᵁ U)) (I ^ n) • ⊤ :
    Submodule Γ(X, O.ι ''ᵁ U) Γ(P, O.ι ''ᵁ U)) at hx
  refine Submodule.smul_induction_on
    (p := fun x => f.app U ((P.restrictAppIso O.ι U).inv x) ∈
      (Ideal.map (toFunctions (A := A) U) (I ^ n) • ⊤ : Submodule Γ((O : Scheme.{0}), U) Γ(E, U)))
    hx ?_ ?_
  · intro a ha m _
    show _ ∈ _
    rw [hmul]
    exact Submodule.smul_mem_smul (hJ a ha) Submodule.mem_top
  · intro y z hy hz
    show _ ∈ _
    rw [map_add, map_add]
    exact Submodule.add_mem _ hy hz
end GlobalTheory.CompanionTheory.GE.ImageOpen
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Sections
end Sections
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
set_option backward.isDefEq.respectTransparency false
end Colimits
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
end Colimits
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
variable [Small.{u} J]
end Colimits
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE
open SupSecs
theorem supsecs {X : Scheme.{0}} {E : X.Modules} (hE : E.IsQuasicoherent) (S T : Subobject E)
    (hS : (S : X.Modules).IsQuasicoherent) (hT : (T : X.Modules).IsQuasicoherent) :
    ((S ⊔ T : Subobject E) : X.Modules).IsQuasicoherent ∧
      ∀ V : X.Opens, IsAffineOpen V →
        secs (S ⊔ T) V = {x | ∃ s ∈ secs S V, ∃ t ∈ secs T V, x = s + t} := by
  rw [sup_eq_imageSubobject]
  refine ⟨GlobalTheory.QCoh.isQuasicoherent_of_iso (imageSubobjectIso (sumMap S T)).symm, fun V hV ↦ ?_⟩
  have hr : secs (imageSubobject (sumMap S T)) V = Set.range ((sumMap S T).app V) := by
    have harrow : (imageSubobject (sumMap S T)).arrow =
        (imageSubobjectIso (sumMap S T)).hom ≫ image.ι (sumMap S T) :=
      (imageSubobject_arrow (sumMap S T)).symm
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := GlobalTheory.QCoh.surjective_factorThruImage_app (sumMap S T) hV
        ((imageSubobjectIso (sumMap S T)).hom.app V a)
      refine ⟨b, ?_⟩
      rw [harrow, ← GlobalTheory.QCoh.app_app, ← hb, GlobalTheory.QCoh.app_app, image.fac]
    · rintro ⟨b, rfl⟩
      refine ⟨(factorThruImageSubobject (sumMap S T)).app V b, ?_⟩
      rw [GlobalTheory.QCoh.app_app, imageSubobject_arrow_comp]
  rw [hr]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, sumMap_app S T V y⟩
  · rintro ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, sumMap_app_add S T V s t⟩
end GlobalTheory.CompanionTheory.GE
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE.ImageOpen
theorem image_on_open : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (O : X.Opens), letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩; ∀ {P : X.Modules} {E : (O : Scheme.{0}).Modules}, IsCoherent P → IsCoherent E → ∀ f : P.restrict O.ι ⟶ E, Epi f → ∀ S : ℕ → Subobject E, ClosedSys I E S → ∀ Sb : ℕ → Subobject P, (∀ e (W : (O : Scheme.{0}).Opens), IsAffineOpen W → ∀ x : Γ(P, O.ι ''ᵁ W), x ∈ secs (Sb e) (O.ι ''ᵁ W) ↔ f.app W ((P.restrictAppIso O.ι W).inv x) ∈ secs (S e) W) → ∀ Bb : Subobject P, (Bb : X.Modules).IsQuasicoherent → (∀ e, Bb ⊔ powSub I P (e + 1) = Sb e) → ∃ B : Subobject E, (B : (O : Scheme.{0}).Modules).IsQuasicoherent ∧ (∀ e, B ⊔ powSub I E (e + 1) = S e) ∧ ∀ (W : (O : Scheme.{0}).Opens), IsAffineOpen W → secs B W = (fun x => f.app W ((P.restrictAppIso O.ι W).inv x)) '' secs Bb (O.ι ''ᵁ W) := by
  intro A _ _ I X _ _ O
  letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩
  intro P E hP hE f hf S hS Sb hSb Bb hBb hBS
  haveI := hP.1
  haveI := hE.1
  haveI : (Bb : X.Modules).IsQuasicoherent := hBb
  haveI : Epi f := hf
  haveI : ((Bb : X.Modules).restrict O.ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  haveI : (P.restrict O.ι).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  let g : (Bb : X.Modules).restrict O.ι ⟶ E := (Scheme.Modules.restrictFunctor O.ι).map Bb.arrow ≫ f
  let B : Subobject E := Subobject.mk (kernel.ι (cokernel.π g))
  have hBq : (B : (O : Scheme.{0}).Modules).IsQuasicoherent := isQuasicoherent_image g
  have hsecs : ∀ (W : (O : Scheme.{0}).Opens), IsAffineOpen W → secs B W =
      (fun x => f.app W ((P.restrictAppIso O.ι W).inv x)) '' secs Bb (O.ι ''ᵁ W) := by
    intro W hW
    rw [secs_image g W hW]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨Bb.arrow.app _ z, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  refine ⟨B, hBq, fun e => ?_, hsecs⟩
  have hBle : Bb ≤ Sb e := hBS e ▸ le_sup_left
  apply le_antisymm
  · refine sup_le ?_ (hS.pow_le e)
    rw [le_iff_secs_subset]
    rintro ⟨W, hW⟩ y hy
    rw [hsecs W hW] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' : x ∈ secs (Sb e) (O.ι ''ᵁ W) :=
      (le_iff_secs_subset _ _).1 hBle ⟨_, hW.image_of_isOpenImmersion O.ι⟩ hx
    exact (hSb e W hW x).1 hx'
  · rw [le_iff_secs_subset]
    rintro ⟨W, hW⟩ y hy
    change y ∈ secs (S e) W at hy
    change y ∈ secs (B ⊔ powSub I E (e + 1)) W
    have hW' : IsAffineOpen (O.ι ''ᵁ W) := hW.image_of_isOpenImmersion O.ι
    rw [(supsecs hE.1 B (powSub I E (e + 1)) hBq (isQuasicoherent_powSub I E e)).2 W hW]
    obtain ⟨z, rfl⟩ := GlobalTheory.QCoh.app_surjective_of_epi_of_isAffineOpen f hW y
    have hx : (P.restrictAppIso O.ι W).hom z ∈ secs (Sb e) (O.ι ''ᵁ W) := (hSb e W hW _).2 hy
    rw [← hBS e, (supsecs hP.1 Bb (powSub I P (e + 1)) hBb (isQuasicoherent_powSub I P e)).2 _ hW']
      at hx
    obtain ⟨s, hs, t, ht, hst⟩ := hx
    refine ⟨f.app W ((P.restrictAppIso O.ι W).inv s), (hsecs W hW).symm ▸ ⟨s, hs, rfl⟩,
      f.app W ((P.restrictAppIso O.ι W).inv t),
      map_mem_secs_powSub I O hP.1 hE.1 f (e + 1) W hW t ht, ?_⟩
    rw [← map_add, ← map_add, ← hst]
    rfl
end GlobalTheory.CompanionTheory.GE.ImageOpen
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
theorem solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (O : X.Opens), letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩; ∀ {P : X.Modules} {E : (O : Scheme.{0}).Modules}, IsCoherent P → IsCoherent E → ∀ f : P.restrict O.ι ⟶ E, Epi f → ∀ S : ℕ → Subobject E, ClosedSys I E S → ∀ Sb : ℕ → Subobject P, (∀ e (W : (O : Scheme.{0}).Opens), IsAffineOpen W → ∀ x : Γ(P, O.ι ''ᵁ W), x ∈ secs (Sb e) (O.ι ''ᵁ W) ↔ f.app W ((P.restrictAppIso O.ι W).inv x) ∈ secs (S e) W) → ∀ Bb : Subobject P, (Bb : X.Modules).IsQuasicoherent → (∀ e, Bb ⊔ powSub I P (e + 1) = Sb e) → ∃ B : Subobject E, (B : (O : Scheme.{0}).Modules).IsQuasicoherent ∧ (∀ e, B ⊔ powSub I E (e + 1) = S e) ∧ ∀ (W : (O : Scheme.{0}).Opens), IsAffineOpen W → secs B W = (fun x => f.app W ((P.restrictAppIso O.ι W).inv x)) '' secs Bb (O.ι ''ᵁ W) := by
  first | exact @GlobalTheory.CompanionTheory.GE.ImageOpen.image_on_open | exact GlobalTheory.CompanionTheory.GE.ImageOpen.image_on_open | (intros; apply GlobalTheory.CompanionTheory.GE.ImageOpen.image_on_open <;> assumption)
