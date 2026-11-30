-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegZ.toH_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:51:27.463985+00:00
-- url     : https://prove2.me/submissions/518b24df-39f5-4c24-a447-34281e231610

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Theorems.hex_6b.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_vmap_sub
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} [StarRing (𝓞 E)]
  {Ω : Type} [Field Ω] {t : SAB H X} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {d : ℕ}
  {M : LieModel t.G ξ (Fin d → Ω)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ
theorem _root_.solution (S : GermSys t ξ M) (p : Cpt ξ)
    (y y' : (Fin d → X.presheaf.stalk p.1) × (Fin d → X.presheaf.stalk p.1)) :
    toH S p (y - y') = toH S p y - toH S p y' := by
  simp [toH, vmap_sub]
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ
