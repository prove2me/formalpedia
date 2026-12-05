-- Prove2me | Theorems.hex_36.hex_37.Thm_WeilConjectures_Etale_TraceFlat_componentIso_baseChange
-- name    : WeilConjectures.Etale.TraceFlat.componentIso_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:33:57.000526+00:00
-- url     : https://prove2.me/theorems/3637216a-7c2f-569a-8f1b-bc38ebfa4eac
-- title:
--   Stalk components of $f_*f^{*}F$ are compatible with base change
-- statement:
--   For a cartesian square $X'=X\times_YY'$ with $f:X\to Y$, $f':X'\to Y'$ (universe $0$), an algebraically closed $K$, a geometric point $s$ of $Y'$ and a fibre point $t'$ of $f'$ over $s$: the identification of the stalk of $f^{*}F$ at the image of $t'$ with $F_{v s}$, transported along the base change isomorphisms, agrees with the identification for $f'$ and $v^{*}F$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for pullback, pushforward and points of the small étale site; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {i : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback i f' f v)
  {K : Type} [Field K] [IsAlgClosed K]
  (s : Spec (.of K) ⟶ Y') (t' : FibPt f' s)
local notation "PB" => smallEtalePullback
local notation "pt" => Scheme.pointSmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.componentIso_baseChange (F : SmallEtaleAbelianSheaf Y) :
    (componentIso f (s ≫ v) F (fibPtEquiv h s t')).inv ≫
      (sheafFiberPullbackIso i t'.val).hom.app ((PB f).obj F) ≫
      (pt t'.val).sheafFiber.map ((sqPullIso f v f' i h.w.symm).hom.app F) =
    (sheafFiberPullbackIso v s).hom.app F ≫
      (componentIso f' s ((PB v).obj F) t').inv := by sorry
