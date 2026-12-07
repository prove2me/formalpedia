-- Prove2me | Theorems.hex_2d.hex_f9.Thm_WeilConjectures_Homological_rightDerivedCompositionNatIso_id_right
-- name    : WeilConjectures.Homological.rightDerivedCompositionNatIso_id_right
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:04:35.524411+00:00
-- url     : https://prove2.me/theorems/2df9a782-43ce-546e-b641-71693c91f2a6
-- title:
--   Normalization of the composition of right derived functors on the right
-- statement:
--   For an additive $F$ preserving injectives and $K\in D^+$, $R(\mathrm{id}\circ F)\cong R\,\mathrm{id}\circ RF$ followed by $R\,\mathrm{id}\cong\mathrm{id}^+\cong\mathrm{id}$ at $RF(K)$ is $R$ of the right unitor.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso rightDerivedOfNatIso rightDerivedCompositionNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "ppId" => WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso
variable [EnoughInjectives A] [EnoughInjectives B]

theorem WeilConjectures.Homological.rightDerivedCompositionNatIso_id_right (F : A ⥤ B) [F.Additive]
    [F.PreservesInjectiveObjects] (K : DerivedCategory.Plus A) :
    (rightDerivedCompositionNatIso F (𝟭 B)).hom.app K ≫
        (rightDerivedExactNatIso (𝟭 B)).hom.app (F.rightDerivedFunctorPlus.obj K) ≫
        (ppId B).hom.app (F.rightDerivedFunctorPlus.obj K) =
      (rightDerivedOfNatIso (Functor.rightUnitor F)).hom.app K := by sorry
