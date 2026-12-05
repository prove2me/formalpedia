-- Prove2me | solution 1 for WeilConjectures.Etale.CohPb.pullbackFreeIso_comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:41.904252+00:00
-- url     : https://prove2.me/submissions/8ffd767f-8fc8-460d-aaa1-f0a0deba0396

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Theorems.hex_88.hex_dc.Thm_WeilConjectures_Etale_leftAdjFreeIso_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CohPb.pullbackFreeIso_comp_inv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A B C : Scheme.{u}}

/-- The identification of pulled-back free sheaves is compatible with composition -/
theorem _root_.solution (a : A ⟶ B) (b : B ⟶ C) (W : C.Etale) :
    (pullbackFreeIso (a ≫ b) W).inv ≫ (smallEtalePullbackComp a b).hom.app _ =
      (freeSheafFunctor _).map ((bcComp a b).hom.app W) ≫ (pullbackFreeIso a _).inv ≫
        (smallEtalePullback a).map (pullbackFreeIso b W).inv := by
  have h := leftAdjFreeIso_comp (smallEtaleSiteTopology A) (smallEtaleSiteTopology B)
    (smallEtaleSiteTopology C) (smallEtaleBaseChange a) (smallEtaleBaseChange b)
    (smallEtaleBaseChange (a ≫ b)) (bcComp a b).symm (smallEtalePullbackPushforwardAdjunction a)
    (smallEtalePullbackPushforwardAdjunction b) (smallEtalePullbackPushforwardAdjunction (a ≫ b)) W
  have hc : (compIso (smallEtaleSiteTopology A) (smallEtaleSiteTopology B)
      (smallEtaleSiteTopology C) (smallEtaleBaseChange a) (smallEtaleBaseChange b)
      (smallEtaleBaseChange (a ≫ b)) (bcComp a b).symm (smallEtalePullbackPushforwardAdjunction a)
      (smallEtalePullbackPushforwardAdjunction b)
      (smallEtalePullbackPushforwardAdjunction (a ≫ b))).inv = (smallEtalePullbackComp a b).hom :=
    rfl
  rw [hc] at h
  rw [Iso.inv_comp_eq]
  erw [h]
  simp only [Category.assoc, Iso.symm_hom]
  erw [← Functor.map_comp_assoc (freeSheafFunctor _), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

end WeilConjectures.Etale.CohPb
end

end
