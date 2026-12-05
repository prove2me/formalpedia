-- Prove2me | solution 1 for WeilConjectures.Etale.ShStalk.mu_relHBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:55.242941+00:00
-- url     : https://prove2.me/submissions/e7a71486-022b-40e0-912e-b4d689ab70d3

import Mathlib
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_d4.hex_42.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ShStalk.mu_relHBaseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe w u

open ProLim CohPb

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

/-- The base change of relative cohomology is compatible with the strict henselization comparison -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I₀ (s' ≫ g)) (k : I₀ s')
    (b : (J₀ s').obj k ⟶ (bcN g s').obj ((J₀ (s' ≫ g)).obj j))
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y)
      ((smallEtaleBaseChange f).obj ((D₀ (s' ≫ g)).obj j))) G q) :
    ProLim.mu (c := cY s' f') (psh s' f') (hpY s' f') q ((smallEtalePullback g').obj G) k
        ((Ext.mk₀ ((freeSheafFunctor _).map (bfp f' s' b))).comp
          (relHBaseChange h q G _ x) (zero_add q)) =
      PhiBC h s' q G
        (ProLim.mu (c := cY (s' ≫ g) f) (psh (s' ≫ g) f) (hpY (s' ≫ g) f) q G j x) := by
  have hy : (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology Y')).map (bfp f' s' b))).comp
      (relHBaseChange h q G ((D₀ (s' ≫ g)).obj j) x) (zero_add q) =
      (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology Y')).map
        (bfp f' s' b ≫ (bcTau h).app ((D₀ (s' ≫ g)).obj j)))).comp
        (pbExt g' q G _ x) (zero_add q) := by
    rw [relHBaseChange_eq, Ext.mk₀_comp_mk₀_assoc,
      (freeSheafFunctor (smallEtaleSiteTopology Y')).map_comp]
  have hθ : (smallEtalePullbackComp (psh s' f') g').hom.app G ≫
      (pstarIso (psh s' f')).inv.app ((smallEtalePullback g').obj G) =
      eqToHom (by rw [phiY_psh]) ≫
        (smallEtalePullbackComp (phiY h s') (psh (s' ≫ g) f)).hom.app G ≫ thetaBC h s' G := by
    simp only [thetaBC, Iso.hom_inv_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  have hL := mu_mk₀_pbExt (c := cY s' f') (psh s' f') (hpY s' f') q g' G
    ((smallEtaleBaseChange f).obj ((D₀ (s' ≫ g)).obj j)) k
    (bfp f' s' b ≫ (bcTau h).app ((D₀ (s' ≫ g)).obj j)) x
  have hR := mk₀_pbExt_mu (c := cY (s' ≫ g) f) (psh (s' ≫ g) f) (hpY (s' ≫ g) f) q G j (phiY h s')
    (psh s' f' ≫ g') (phiY_psh h s') (tY h s') (thetaBC h s' G) x
  have hσ := congrArg (freeSheafFunctor (smallEtaleSiteTopology (Ysh s' f'))).map
    ((sections_eq h s' j k b).trans (Category.assoc _ _ _))
  have hM := congrArg (ProLim.mu (c := cY s' f') (psh s' f') (hpY s' f') q
    ((smallEtalePullback g').obj G) k) hy
  exact (hM.trans hL).trans ((nf_congr _ hσ hθ).trans ((PhiBC_apply h s' q G _).trans hR).symm)

end WeilConjectures.Etale.ShStalk
end

end
