-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_of_openClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:59:22.85632+00:00
-- url     : https://prove2.me/submissions/0b17569c-c8b5-46b4-8ef7-7193f580dbbf

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_of_openClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section OpenClosedIso

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- A morphism of étale sheaves is an isomorphism if it is on an open subscheme and on its closed complement -/
theorem _root_.solution {A B : SmallEtaleAbelianSheaf X} (f : A ⟶ B)
    [h₁ : IsIso ((restr (jCompl i)).map f)] [h₂ : IsIso ((smallEtalePullback i).map f)] :
    IsIso f := by
  have hP := isConservative_openClosed (jCompl i) i (openCompl_cover i)
  have : ∀ Φ : (ocPoints (jCompl i) i).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map f) := by
    rintro ⟨_, ⟨t⟩⟩
    cases t with
    | inl t =>
      refine (NatIso.isIso_map_iff (sheafFiberOpenIso (jCompl i) i t) f).2 ?_
      simp only [Functor.comp_map]
      infer_instance
    | inr t =>
      refine (NatIso.isIso_map_iff (sheafFiberClosedIso (jCompl i) i t) f).2 ?_
      simp only [Functor.comp_map]
      infer_instance
  exact (hP.jointlyReflectIsomorphisms Ab.{1}).isIso f

end OpenClosedIso

section ShriekPush

variable {Zb Ub Xb : Scheme.{0}} (i' : Zb ⟶ Ub) [IsClosedImmersion i'] (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι] [IsClosedImmersion (i' ≫ ι)]

end ShriekPush

end WeilConjectures.Etale
end

end
