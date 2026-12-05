-- Prove2me | solution 1 for GlobalTheory.FlagZ.isImmersion_of_X_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:21.944421+00:00
-- url     : https://prove2.me/submissions/f971c6c0-b02f-4e36-bd3d-8a3cf9968e0d

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
private theorem portHelper644f8317be39 : Function.Bijective (fnOn (A := A) ⊤) := by
  have : ⇑(fnOn (A := A) ⊤) = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
    funext fun a => resG_self (X := Sp A) le_top _
  rw [this]
  exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv
end GlobalTheory.ProjSpace
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.FlagZ

theorem solution {σ : Type} {Y : Scheme.{0}} (f : Sp (MvPolynomial σ ℤ) ⟶ Y) (U : Y.Opens)
    (h : ⊤ ≤ f ⁻¹ᵁ U) (hX : ∀ s, fnOn ⊤ (MvPolynomial.X s) ∈ (f.appLE U ⊤ h).hom.range) : IsImmersion f := by
  choose t ht using hX
  let ψ : CommRingCat.of (MvPolynomial σ ℤ) ⟶ Γ(Y, U) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom _) t)
  have e : ψ ≫ f.appLE U ⊤ h = CommRingCat.ofHom (fnOn ⊤) := by
    ext1
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun s => ?_
    rw [CommRingCat.hom_ofHom, ← ht s]
    simp [ψ]
  have i₁ : IsIso (CommRingCat.ofHom (fnOn (A := MvPolynomial σ ℤ) ⊤)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 GlobalTheory.ProjSpace.portHelper644f8317be39
  have i₂ : IsIso (⊤ : (Sp (MvPolynomial σ ℤ)).Opens).toSpecΓ :=
    (isAffineOpen_top _).isoSpec.isIso_hom
  have i₃ : IsImmersion (f.resLE U ⊤ h ≫ U.toSpecΓ ≫ Spec.map ψ) := by
    rw [← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, ← Spec.map_comp, e]
    infer_instance
  have i₄ : IsImmersion (f.resLE U ⊤ h) := IsImmersion.of_comp _ (U.toSpecΓ ≫ Spec.map ψ)
  have e₂ : f = (Sp (MvPolynomial σ ℤ)).topIso.inv ≫ f.resLE U ⊤ h ≫ U.ι := by
    rw [Scheme.Hom.resLE_comp_ι, ← Scheme.topIso_hom, Iso.inv_hom_id_assoc]
  rw [e₂]
  infer_instance
