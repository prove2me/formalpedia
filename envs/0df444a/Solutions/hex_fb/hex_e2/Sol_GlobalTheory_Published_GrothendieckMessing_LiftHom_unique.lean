-- Prove2me | solution 1 for GlobalTheory.Published.GrothendieckMessing.LiftHom.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:40:40.974769+00:00
-- url     : https://prove2.me/submissions/74b7cecd-d4cd-4d6d-bcec-9597823982b9

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Theorems.hex_31.hex_56.Thm_GlobalTheory_DeRham_push_mem_liftFil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.GrothendieckMessing
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I}
  {π : R →+* R₀} {g g' : ℕ} {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {A A' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {j : B₀.left ⟶ B.left}
namespace GlobalTheory.Published.GrothendieckMessing
namespace LiftHom
theorem _root_.solution (H : LiftHom κ π) (h : IsGrpPullback A₀ A (spMap π) i)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom)
    (k : IsGrpPullback B₀ B (spMap π) j) (hB : IsAbelianScheme B)
    (hg' : SmoothOfRelativeDimension g' B.hom) (f₀ : A₀ ⟶ B₀) [IsMonHom f₀] {f f' : A ⟶ B}
    [IsMonHom f] [IsMonHom f'] (e : i ≫ f.left = f₀.left ≫ j) (e' : i ≫ f'.left = f₀.left ≫ j) :
    f = f' :=
  (H g A₀ A i h hA hg g' B₀ B j k hB hg' f₀ fun _ hd ↦ push_mem_liftFil κ h k f₀ f e hd).unique
    ⟨inferInstance, e⟩ ⟨inferInstance, e'⟩
end LiftHom
end GlobalTheory.Published.GrothendieckMessing
