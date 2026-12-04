-- Prove2me | solution 1 for GlobalTheory.ProjSpace.exists_lift_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:38:46.071318+00:00
-- url     : https://prove2.me/submissions/53467dd7-4130-4d7b-ab7c-e326ab1b4394

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
namespace GlobalTheory.ProjSpace
theorem _root_.solution {X : Scheme.{0}} (ι : Z ⟶ X) [IsClosedImmersion ι] (φ : Y ⟶ X) {κ : Type}
    (U : κ → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hc : ⨆ i, U i = ⊤)
    (H : ∀ i s, (ι.app (U i)).hom s = 0 → (φ.app (U i)).hom s = 0) : ∃ ψ : Y ⟶ Z, ψ ≫ ι = φ := by
  have loc : ∀ i, ∃ ψ : (φ ⁻¹ᵁ U i).toScheme ⟶ Z, ψ ≫ ι = (φ ⁻¹ᵁ U i).ι ≫ φ := fun i => by
    let ρ := (ι.app (U i)).hom.liftOfSurjective (ι.app_surjective _ (hU i)) ⟨(φ.app (U i)).hom, H i⟩
    have hρ : ι.app (U i) ≫ CommRingCat.ofHom ρ = φ.app (U i) :=
      CommRingCat.hom_ext (RingHom.liftOfSurjective_comp _ _ _)
    refine ⟨(φ ⁻¹ᵁ U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ) ≫ ((hU i).preimage ι).fromSpec, ?_⟩
    rw [Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec ι (hU i) _ le_rfl,
      ← Scheme.Hom.app_eq_appLE, ← Spec.map_comp_assoc, hρ, Scheme.Hom.app_eq_appLE,
      Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, IsAffineOpen.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]
  choose ψ hψ using loc
  have hc' : ⨆ i, φ ⁻¹ᵁ U i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hc]; rfl
  refine ⟨(Y.openCoverOfIsOpenCover _ hc').glueMorphisms ψ fun i j => ?_, ?_⟩
  · exact (cancel_mono ι).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hψ i)).trans
      ((pullback.condition_assoc _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hψ j))).symm)))
  · refine (Y.openCoverOfIsOpenCover _ hc').hom_ext _ _ fun i => ?_
    exact (Scheme.Cover.ι_glueMorphisms_assoc _ _ _ i _).trans (hψ i)
end GlobalTheory.ProjSpace
