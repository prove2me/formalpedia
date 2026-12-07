-- Prove2me | Theorems.hex_19.hex_af.Thm_WeilConjectures_Homological_rightDerivedCompositionNatIso_id_left
-- name    : WeilConjectures.Homological.rightDerivedCompositionNatIso_id_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:45.739074+00:00
-- url     : https://prove2.me/theorems/19afabb2-9622-5a43-b9eb-715e2d2e559f
-- title:
--   Normalization of the composition of right derived functors on the left
-- statement:
--   For an additive $F$ and $K\in D^+$, $R(F\circ\mathrm{id})\cong RF\circ R\,\mathrm{id}$ followed by $RF$ of $R\,\mathrm{id}\cong\mathrm{id}^+\cong\mathrm{id}$ is $R$ of the left unitor.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_5f.Def_WeilConjectures_Homological_DerivedPushCompositionNatIsoIdRightDefs

attribute [local instance] WeilConjectures.Homological.o3bc5gb1IdPresInjA WeilConjectures.Etale.o3bc5gb1PreservesInjective WeilConjectures.Etale.o3bc5gb1IdPreservesInjective

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso rightDerivedOfNatIso rightDerivedCompositionNatIso)
open WeilConjectures.Homological
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "ppId" => WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso
variable [EnoughInjectives A] [EnoughInjectives B]
omit [EnoughInjectives B]

theorem WeilConjectures.Homological.rightDerivedCompositionNatIso_id_left (F : A ⥤ B) [F.Additive]
    (K : DerivedCategory.Plus A) :
    (rightDerivedCompositionNatIso (𝟭 A) F).hom.app K ≫
        F.rightDerivedFunctorPlus.map ((rightDerivedExactNatIso (𝟭 A)).hom.app K ≫
          (ppId A).hom.app K) =
      (rightDerivedOfNatIso (Functor.leftUnitor F)).hom.app K := by sorry
