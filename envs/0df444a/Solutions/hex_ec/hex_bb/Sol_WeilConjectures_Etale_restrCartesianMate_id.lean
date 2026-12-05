-- Prove2me | solution 1 for WeilConjectures.Etale.restrCartesianMate_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:30.572532+00:00
-- url     : https://prove2.me/submissions/6c610a73-5767-47ac-be00-2bcbf4500189

import Mathlib
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Theorems.hex_4b.hex_05.Thm_WeilConjectures_Etale_sqPullIso_id
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrCartesianMate_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.Etale.TraceFlat (restrCartesianMate restrCartesianMate_eq_sqPullIso)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PB" => smallEtalePullback

section Faisceaux

variable {X Y X' : Scheme.{0}}

/-- The restriction mate of the identity square -/
theorem _root_.solution (vX : X' ⟶ X) (h : IsPullback vX (𝟙 X') (𝟙 X) vX)
    (G : SmallEtaleAbelianSheaf X) :
    (PB vX).map ((restrIdIso X).inv.app G) ≫ (restrCartesianMate (𝟙 X) vX vX (𝟙 X') h).app G =
      (restrIdIso X').inv.app ((PB vX).obj G) := by
  have e := restrCartesianMate_eq_sqPullIso (𝟙 X) vX vX (𝟙 X') h G
  have s := sqPullIso_id vX h.w.symm G
  rw [← cancel_mono ((restrIsoPullback (𝟙 X')).hom.app ((PB vX).obj G)), Category.assoc, e]
  simp only [restrIdIso, Iso.trans_inv, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id]
  rw [← Functor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← cancel_mono ((smallEtalePullbackId X').hom.app ((PB vX).obj G)), Category.assoc, s,
    Iso.inv_hom_id_app, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

end Faisceaux

end WeilConjectures.Etale
end

end
