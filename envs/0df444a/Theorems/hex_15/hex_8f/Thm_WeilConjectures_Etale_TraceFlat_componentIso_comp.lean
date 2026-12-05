-- Prove2me | Theorems.hex_15.hex_8f.Thm_WeilConjectures_Etale_TraceFlat_componentIso_comp
-- name    : WeilConjectures.Etale.TraceFlat.componentIso_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:14.45378+00:00
-- url     : https://prove2.me/theorems/158fdad9-c507-59fc-bece-b3436f13205d
-- title:
--   Stalk components of pullbacks are compatible with composition
-- statement:
--   For $f:X\to Y$, $g:Y\to Z$ (universe $0$), a geometric point $s$ of $Z$ with algebraically closed field and a fibre point $t$ of $g\circ f$, the identification of the stalk at $t$ of $(g\circ f)^{*}F$ with $F_s$ factors through the identification for $g$ at $f\circ t$ and the stalk isomorphism for $f$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for pullback, pushforward and points of the small étale site; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
local notation "PB" => smallEtalePullback
local notation "pt" => Scheme.pointSmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.componentIso_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z)
    (t : FibPt (f ≫ g) s) (F : SmallEtaleAbelianSheaf Z) :
    let u : FibPt g s := ⟨t.val ≫ f, (Category.assoc _ _ _).trans t.property⟩
    (componentIso (f ≫ g) s F t).inv ≫
      (pt t.val).sheafFiber.map ((smallEtalePullbackComp f g).hom.app F) =
    (componentIso g s F u).inv ≫ (sheafFiberPullbackIso f t.val).hom.app ((PB g).obj F) := by sorry
