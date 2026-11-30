-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:16.896841+00:00
-- url     : https://prove2.me/submissions/6dc624b3-9cb4-4a86-9493-24f1145c3179

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_39.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_spec_comp__612e66254efe
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spec_cancel
import Theorems.hex_dd.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_surj_fst
import Theorems.hex_b4.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_point_eq__58c8398f18c5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (hc : IsChart J J₀) (hε : IsUnitIn J x ε) (u : LieEx.ob x M ⟶ G)
    (hu : LieEx.zsec x ≫ u = 1) :
    ∃ f : B →+* TrivSqZeroExt T M, u.left = Spec.map (CommRingCat.ofHom f) ≫ J ∧ Lifts A ε f := by
  have e : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom T T M).toRingHom) ≫ u.left =
      Spec.map (CommRingCat.ofHom ε) ≫ J := by
    rw [hε]
    exact congrArg (fun k : Over.mk x ⟶ G => k.left) hu
  have hr : Set.range u.left ⊆ Set.range J := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := surj_fst (M := M) y
    refine ⟨Spec.map (CommRingCat.ofHom ε) z, ?_⟩
    have := congrArg (fun k : Spec (CommRingCat.of T) ⟶ G.left => k z) e
    simpa using this.symm
  have hL := IsOpenImmersion.lift_fac J u.left hr
  obtain ⟨f, hf⟩ : ∃ f : B →+* TrivSqZeroExt T M, Spec.map (CommRingCat.ofHom f) =
      IsOpenImmersion.lift J u.left hr :=
    ⟨(Spec.preimage (IsOpenImmersion.lift J u.left hr)).hom, by simpa using Spec.map_preimage _⟩
  have hu' : u.left = Spec.map (CommRingCat.ofHom f) ≫ J := by rw [hf, hL]
  refine ⟨f, hu', ?_, ?_⟩
  · have : (TrivSqZeroExt.fstHom T T M).toRingHom.comp f = ε := by
      apply spec_cancel J
      rw [← spec_comp', Category.assoc, ← hu', e]
    exact fun b => congrArg (fun k : B →+* T => k b) this
  · have : f.comp (algebraMap A B) =
        (algebraMap T (TrivSqZeroExt T M)).comp (ε.comp (algebraMap A B)) := by
      apply spec_cancel J₀
      calc Spec.map (CommRingCat.ofHom (f.comp (algebraMap A B))) ≫ J₀
          = Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ J₀ := by
            rw [← spec_comp', Category.assoc]
        _ = u.left ≫ G.hom := by rw [← hc, hu', Category.assoc]
        _ = Spec.map (CommRingCat.ofHom (algebraMap T (TrivSqZeroExt T M))) ≫ x := Over.w u
        _ = _ := by rw [point_eq' hc hε, ← Category.assoc, spec_comp']
    intro a
    have := congrArg (fun k : A →+* TrivSqZeroExt T M => (k a).snd) this
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using this
end GlobalTheory.CompanionTheory.Ar.LieVB
