-- Prove2me | solution 1 for WeilConjectures.Etale.eZero_comp_isoRightDerivedObj_inv_comp_rightDerivedZeroIsoSelf_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:53:55.229901+00:00
-- url     : https://prove2.me/submissions/76370252-434e-491d-a873-33c278d248bd

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eZero_comp_isoRightDerivedObj_inv_comp_rightDerivedZeroIsoSelf_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (eZero)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

/-- The degree-zero reading of a pushforward through an injective resolution is the identity -/
theorem _root_.solution {W Z : Scheme.{0}}
    (p : W ⟶ Z) {F : SmallEtaleAbelianSheaf W} (P : InjectiveResolution F) :
    eZero p P ≫ (P.isoRightDerivedObj (smallEtalePushforward p) 0).inv ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app F = 𝟙 _ := by
  have e := P.toRightDerivedZero_eq (smallEtalePushforward p)
  have e' : eZero p P ≫ (P.isoRightDerivedObj (smallEtalePushforward p) 0).inv =
      (smallEtalePushforward p).toRightDerivedZero.app F := by
    rw [e]
    simp only [Category.assoc]
    rfl
  rw [← Category.assoc, e']
  exact (smallEtalePushforward p).rightDerivedZeroIsoSelf.inv_hom_id_app F

end WeilConjectures.Etale
end

end
