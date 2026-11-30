-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.gm_chartGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:27:14.923809+00:00
-- url     : https://prove2.me/submissions/0d195252-13d4-49b7-84a1-610fc1c3a45c

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_72.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleSectionDifferenceGenerator
import Theorems.hex_72.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Coc_gm_gUnit
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc
variable {X Y Z : Scheme.{0}} (L : LB X)
namespace GlobalTheory.CompanionTheory.Ar.Coc
theorem _root_.solution (f f' : Y ⟶ X) (b : L.ι) (hb : ∀ y, f y ∈ L.U b) (hb' : ∀ y, f' y ∈ L.U b)
    (i : Fin 2 → L.ι) (r : Z ⟶ Y) (z : Z) (hz : r z ∈ LB.wchart L ![f, f'] i) :
    gm r z (LB.wchart L ![f, f'] i) ((chartGen L f f' b hb hb').s i) =
      gm (r ≫ f) z _ (L.g (i 0) b) * (gm (r ≫ f') z _ (L.g (i 1) b))⁻¹ :=
  (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_gUnit L f _ _ _ r z hz)
    ((map_inv _ _).trans (congrArg _ (gm_gUnit L f' _ _ _ r z hz))))
end GlobalTheory.CompanionTheory.Ar.Coc
