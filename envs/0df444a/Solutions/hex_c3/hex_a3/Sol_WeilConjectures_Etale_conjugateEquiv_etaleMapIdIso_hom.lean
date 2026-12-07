-- Prove2me | solution 1 for WeilConjectures.Etale.conjugateEquiv_etaleMapIdIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:52.938123+00:00
-- url     : https://prove2.me/submissions/ab57bc38-8eb6-4ddf-93e8-88f784fadbf4

import Mathlib
import Definitions.hex_db.hex_1d.Def_WeilConjectures_Etale_EtaleMapIdIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.conjugateEquiv_etaleMapIdIso_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open private FiniteFields.Etale.smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

namespace WeilConjectures.Etale

private theorem forget_preimage_left (X : Scheme.{0}) {W W' : SmallEtaleSite X}
    (f : (Scheme.Etale.forget X).obj W ⟶ (Scheme.Etale.forget X).obj W') :
    ((Scheme.Etale.forget X).preimage f).left = f.left :=
  congrArg (fun g ↦ g.left) ((Scheme.Etale.forget X).map_preimage f)

/-- The étale-site identification for the identity is conjugate to base change along the identity -/
theorem _root_.solution (X : Scheme.{0}) :
    conjugateEquiv Adjunction.id (etaleMapAdj (𝟙 X)) (etaleMapIdIso X).hom =
      (FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv := by
  ext W
  apply MorphismProperty.Over.Hom.ext
  rw [conjugateEquiv_apply_app]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  apply pullback.hom_ext
  · simp [conjugateEquiv_apply_app, etaleMapAdj, etaleMapIdIso,
      FiniteFields.Etale.smallEtaleBaseChangeIdIso, forget_preimage_left, Over.pullbackId,
      conjugateIsoEquiv_apply_inv, MorphismProperty.Over.pullbackCompForgetIso,
      smallEtaleBaseChange, MorphismProperty.Over.pullback_map_left]
    rfl
  · simp [conjugateEquiv_apply_app, etaleMapAdj, etaleMapIdIso,
      FiniteFields.Etale.smallEtaleBaseChangeIdIso, forget_preimage_left, Over.pullbackId,
      conjugateIsoEquiv_apply_inv, MorphismProperty.Over.pullbackCompForgetIso,
      smallEtaleBaseChange, MorphismProperty.Over.pullback_map_left]
    rfl

end WeilConjectures.Etale
end

end
