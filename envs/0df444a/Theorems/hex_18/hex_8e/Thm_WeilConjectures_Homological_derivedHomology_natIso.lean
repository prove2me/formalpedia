-- Prove2me | Theorems.hex_18.hex_8e.Thm_WeilConjectures_Homological_derivedHomology_natIso
-- name    : WeilConjectures.Homological.derivedHomology_natIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:06.714598+00:00
-- url     : https://prove2.me/theorems/188e59ee-218c-5f7c-8f09-44dd759e29be
-- title:
--   Cohomology of the derived isomorphism induced by an isomorphism of exact functors
-- statement:
--   For $e:F\cong G$ exact and $M\in D(A)$: $H^i$ of $D(e)$ followed by `dHN G i` equals `dHN F i` followed by $e$ at $H^iM$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso)
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

theorem WeilConjectures.Homological.derivedHomology_natIso {F G : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) (i : ℤ) (M : DerivedCategory A) :
    (DerivedCategory.homologyFunctor B i).map ((derivedNatIso e).hom.app M) ≫ (dHN G i).hom.app M =
      (dHN F i).hom.app M ≫ e.hom.app ((DerivedCategory.homologyFunctor A i).obj M) := by sorry
