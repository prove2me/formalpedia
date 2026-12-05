-- Prove2me | Theorems.hex_15.hex_e4.Thm_WeilConjectures_Etale_derivedCompIso_Q
-- name    : WeilConjectures.Etale.derivedCompIso_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:32.398054+00:00
-- url     : https://prove2.me/theorems/15e486c8-71d6-566d-b5ca-1ece61f28ec5
-- title:
--   The composition isomorphism of derived exact functors on the image of a complex
-- statement:
--   For exact $F$, $H$ and a complex $P$, $D(HF)\cong D(H)D(F)$ at the image of $P$ is read through the factorizations of $D(F)$, $D(H)$, $D(HF)$ through complexes and the termwise composition isomorphism.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedCompIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

theorem WeilConjectures.Etale.derivedCompIso_Q (P : CochainComplex C ℤ) :
    (derivedCompIso F H).hom.app (DerivedCategory.Q.obj P) =
      H.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
        H.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj P) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)).hom.app P) ≫
        (F ⋙ H).mapDerivedCategoryFactors.inv.app P := by sorry
