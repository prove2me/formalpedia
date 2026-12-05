-- Prove2me | Theorems.hex_2b.hex_18.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativeAmbientCoordinate
-- name    : WeilConjectures.PoincareDuality.TraceFK.refinementRelativeAmbientCoordinate
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:58.766159+00:00
-- url     : https://prove2.me/theorems/2b181547-a21e-55c5-88ca-e47e6a071083
-- title:
--   The relative comparison along a refinement, in coordinates
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. On stalks at geometric points, the comparison along the refinement is the identity on coordinates.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.refinementRelativeAmbientCoordinate {U P Q Y : Scheme.{0}} (j : U ⟶ P)
    (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (t : FibPt (r ≫ p) s) (F : SmallEtaleAbelianSheaf Y) :
    let u : FibPt p s := ⟨t.val ≫ r, (Category.assoc _ _ _).trans t.property⟩
    (sheafFiberPullbackIso r t.val).hom.app
        ((shriek j').obj ((smallEtalePullback (j' ≫ p)).obj F)) ≫
      (Scheme.pointSmallEtale t.val).sheafFiber.map (refinementRelativePullMap j j' h p F) ≫
      (Scheme.pointSmallEtale t.val).sheafFiber.map ((forgetSupport j (r ≫ p)).app F) ≫
      (componentIso (r ≫ p) s F t).hom =
    (Scheme.pointSmallEtale u.val).sheafFiber.map ((forgetSupport j' p).app F) ≫
      (componentIso p s F u).hom := by sorry
