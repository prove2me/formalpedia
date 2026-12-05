-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.PhiBC_eq_res
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:09.481989+00:00
-- url     : https://prove2.me/submissions/e0e49c0a-decb-44cf-a647-ce4939cd5eaa

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.PhiBC_eq_res`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open ProLim CohPb

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Main

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

/-- The base change map on stalks is a restriction map -/
theorem _root_.solution {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X') (q : ℕ)
    (G : SmallEtaleAbelianSheaf Y) (w) :
    PhiBC h s' q G w = (GabberAffine.res (phiY h s') ((smallEtalePullback (psh (s' ≫ g) f)).obj G) q
      (w.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaBC h s' G)) (add_zero q) := by
  rw [PhiBC_apply, ← Ext.comp_assoc_of_third_deg_zero, Gabber.res_apply, CohPb.pbExt_apply,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

variable [IsIntegralHom g] [UniversallyInjective g] [Surjective g]

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
