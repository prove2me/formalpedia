-- Prove2me | Theorems.hex_38.hex_9e.Thm_WeilConjectures_Homological_derivedSingle_compIso
-- name    : WeilConjectures.Homological.derivedSingle_compIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:06.04231+00:00
-- url     : https://prove2.me/theorems/389ee6cb-3fac-5d96-989e-4672ce440ed8
-- title:
--   Single complexes and the composition of derived exact functors
-- statement:
--   For exact $F$, $G$, $n$ and $X$: $D(GF)(X[-n])\cong(GFX)[-n]$ is $D(G)$ of $D(F)(X[-n])\cong(FX)[-n]$ followed by $D(G)((FX)[-n])\cong(GFX)[-n]$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedCompIso)
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

theorem WeilConjectures.Homological.derivedSingle_compIso (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (n : ℤ) (X : A) :
    (derivedCompIso F G).hom.app ((DerivedCategory.singleFunctor A n).obj X) ≫
        ((F ⋙ G).mapDerivedCategorySingleFunctor n).hom.app X =
      G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor n).hom.app X) ≫
        (G.mapDerivedCategorySingleFunctor n).hom.app (F.obj X) := by sorry
