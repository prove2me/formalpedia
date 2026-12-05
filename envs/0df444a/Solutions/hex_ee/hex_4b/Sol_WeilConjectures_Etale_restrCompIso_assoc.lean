-- Prove2me | solution 1 for WeilConjectures.Etale.restrCompIso_assoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:18.256152+00:00
-- url     : https://prove2.me/submissions/73597d42-cc36-45c5-a7a3-84cb9378302e

import Mathlib
import Definitions.hex_c3.hex_23.Def_WeilConjectures_Etale_RestrCompIsoAssocDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrCompIso_assoc`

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

namespace WeilConjectures.Etale

universe u

/-- Associativity of the composition isomorphisms of étale restrictions -/
theorem _root_.solution {U V W Z : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ Z) [Etale a] [Etale b]
    [Etale c] (F : SmallEtaleAbelianSheaf Z) :
    (restrCompIso a (b ≫ c)).hom.app F ≫ (restr a).map ((restrCompIso b c).hom.app F) =
      eqToHom (restr_obj_congr (Category.assoc a b c).symm F) ≫ (restrCompIso (a ≫ b) c).hom.app F ≫
        (restrCompIso a b).hom.app ((restr c).obj F) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W'
  simp [restrCompIso, etaleMapCompIso, Functor.sheafPushforwardContinuousIso,
    Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousComp, restr]
  repeat erw [Category.comp_id]
  repeat erw [Category.id_comp]

end WeilConjectures.Etale
end

end
