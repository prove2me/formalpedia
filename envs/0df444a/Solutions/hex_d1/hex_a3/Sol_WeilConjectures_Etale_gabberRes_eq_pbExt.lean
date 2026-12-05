-- Prove2me | solution 1 for WeilConjectures.Etale.gabberRes_eq_pbExt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:59.853258+00:00
-- url     : https://prove2.me/submissions/4e4e6d80-85c2-45ef-80f9-3a7cb22be7b3

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.gabberRes_eq_pbExt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.CohPb

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- Restriction in $\operatorname{Ext}$ through pullback -/
theorem _root_.solution {X Z : Scheme.{u}} (π : Z ⟶ X) (F : SmallEtaleAbelianSheaf X)
    (y : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F 1) :
    WeilConjectures.Etale.GabberAffine.res π F 1 y =
      (Ext.mk₀ ((freeSheafFunctor _).map (WeilConjectures.Etale.GabberAffine.tZ π))).comp
        (pbExt π 1 F (topEtale X) y) (zero_add 1) := by
  rw [pbExt_apply, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

end WeilConjectures.Etale
end

end
