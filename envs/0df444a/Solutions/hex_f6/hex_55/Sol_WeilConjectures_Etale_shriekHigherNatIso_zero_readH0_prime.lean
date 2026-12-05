-- Prove2me | solution 1 for WeilConjectures.Etale.shriekHigherNatIso_zero_readH0_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:01:08.751187+00:00
-- url     : https://prove2.me/submissions/305d1e87-bcde-446d-9bbc-54e801bd83ec

import Mathlib
import Definitions.hex_35.hex_41.Def_WeilConjectures_Etale_ShriekHigherNatIsoZeroReadH0Defs

attribute [local instance] WeilConjectures.Etale.znhShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekHigherNatIso_zero_readH0_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero reading of compactly supported direct image, degree written $2(0+0)$ -/
theorem _root_.solution {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    (Λ : SmallEtaleAbelianSheaf X) :
    (shriekHigherNatIso j p (2 * (0 + 0))).hom.app Λ ≫ (higherDirectImageZeroIso p).hom.app ((shriek j).obj Λ) =
      (Hp _ (((2 * (0 + 0) : ℕ)) : ℤ)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ)) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward p) (2 * (0 + 0))).hom.app ((shriek j).obj Λ) ≫
        (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app ((shriek j).obj Λ) := by
  have h2 : (higherDirectImageRightDerivedNatIso p (2 * (0 + 0))).inv.app ((shriek j).obj Λ) ≫
      (higherDirectImageZeroIso p).hom.app ((shriek j).obj Λ) =
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app ((shriek j).obj Λ) := by
    simp [higherDirectImageRightDerivedNatIso]
  simp only [shriekHigherNatIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.id_comp, Category.assoc, Functor.comp_map]
  erw [h2]
  rfl

end WeilConjectures.Etale
end

end
