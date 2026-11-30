-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.exists_map_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:22.969004+00:00
-- url     : https://prove2.me/submissions/c703cd7d-8940-45f3-811c-2415de758e04

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_35.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_val_injective
import Theorems.hex_8a.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_val_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution [IsAffine Y] (θ : Spec (CommRingCat.of Ω) ⟶ Y)
    {ζ : Spec (CommRingCat.of Ω') ⟶ W} (hg : IsCptGen ζ) (hall : ∀ q : W, genPt ζ ⤳ q) (i : Ω →+* Ω')
    (h : ∀ (s : Γ(Y, ⊤)) (q : Cpt ζ), i ((val θ).hom s) ∈ regAt ζ q) :
    ∃ g : W ⟶ Y, ζ ≫ g = Spec.map (CommRingCat.ofHom i) ≫ θ := by
  have hb : Function.Bijective (val ζ).hom.rangeRestrict :=
    ⟨fun a b hab => val_injective hg hall (congrArg Subtype.val hab), RingHom.rangeRestrict_surjective _⟩
  let e := RingEquiv.ofBijective _ hb
  have hr : ∀ s, i ((val θ).hom s) ∈ (val ζ).hom.range := fun s =>
    exists_val_eq hg hall _ (h s)
  let φ₀ : Γ(Y, ⊤) →+* (val ζ).hom.range := (i.comp (val θ).hom).codRestrict _ hr
  let φ : Γ(Y, ⊤) ⟶ Γ(W, ⊤) := CommRingCat.ofHom (e.symm.toRingHom.comp φ₀)
  have hφ : φ ≫ val ζ = val θ ≫ CommRingCat.ofHom i := by
    ext s
    have : (val ζ).hom.rangeRestrict (e.symm (φ₀ s)) = φ₀ s := e.apply_symm_apply _
    exact congrArg Subtype.val this
  refine ⟨W.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv, ?_⟩
  rw [← cancel_mono Y.isoSpec.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_naturality,
    ← SpecMap_ΓSpecIso_hom]
  have L : Spec.map (Scheme.ΓSpecIso (CommRingCat.of Ω')).hom ≫ Spec.map ζ.appTop ≫ Spec.map φ =
      Spec.map (φ ≫ val ζ) := by simp [val, Spec.map_comp]
  have R : Spec.map (CommRingCat.ofHom i) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom ≫
      Spec.map θ.appTop = Spec.map (val θ ≫ CommRingCat.ofHom i) := by simp [val, Spec.map_comp]
  rw [L, ← SpecMap_ΓSpecIso_hom, R, hφ]
end GlobalTheory.CompanionTheory.Ar.CoordMap
