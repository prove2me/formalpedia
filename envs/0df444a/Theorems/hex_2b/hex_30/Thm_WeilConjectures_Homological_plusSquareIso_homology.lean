-- Prove2me | Theorems.hex_2b.hex_30.Thm_WeilConjectures_Homological_plusSquareIso_homology
-- name    : WeilConjectures.Homological.plusSquareIso_homology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:33.681189+00:00
-- url     : https://prove2.me/theorems/2b30ed11-d012-5cc0-8eac-a9d48ef45127
-- title:
--   Cohomology of a square of exact functors on $D^+$
-- statement:
--   For $\alpha:F_1F_2\cong F_3F_4$ of exact functors, $i$ and $M\in D^+$: $H^i$ of `plusSquareIso α` followed by the identifications for $F_4$, $F_3$ equals the identifications for $F_2$, $F_1$ followed by $\alpha$ at $H^iM$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

theorem WeilConjectures.Homological.plusSquareIso_homology (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (i : ℤ) (M : DerivedCategory.Plus A) :
    (DerivedCategory.Plus.homologyFunctor D i).map ((plusSquareIso α).hom.app M) ≫
        (exactPlusHomologyNatIso F₄ i).hom.app ((pullPlus F₃).obj M) ≫
        F₄.map ((exactPlusHomologyNatIso F₃ i).hom.app M) =
      (exactPlusHomologyNatIso F₂ i).hom.app ((pullPlus F₁).obj M) ≫
        F₂.map ((exactPlusHomologyNatIso F₁ i).hom.app M) ≫
        α.hom.app ((DerivedCategory.Plus.homologyFunctor A i).obj M) := by sorry
