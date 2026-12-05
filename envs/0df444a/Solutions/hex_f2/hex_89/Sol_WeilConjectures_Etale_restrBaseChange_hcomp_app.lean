-- Prove2me | solution 1 for WeilConjectures.Etale.restrBaseChange_hcomp_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:55.151902+00:00
-- url     : https://prove2.me/submissions/00a07aea-b694-4595-a01a-6162ea83bdc6

import Mathlib
import Definitions.hex_d1.hex_56.Def_WeilConjectures_Etale_RestrCompPlusIso
import Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
import Theorems.hex_4d.hex_c2.Thm_WeilConjectures_Etale_derivedPushExchange_hom_eq
import Theorems.hex_76.hex_84.Thm_WeilConjectures_Homological_mateEquiv_symm_hcomp_conjugate_app
import Theorems.hex_bc.hex_14.Thm_WeilConjectures_Homological_pseudofunctorExchange_hcomp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrBaseChange_hcomp_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological WeilConjectures.Etale.DerivedPushCocycle
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {X'' X' X Y'' Y' Y : Scheme.{0}} {a' : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {a : Y' ⟶ Y}
  {b' : X'' ⟶ X'} {r'' : X'' ⟶ Y''} {b : Y'' ⟶ Y'}

/-- Horizontal pasting of derived restriction base change maps -/
theorem _root_.solution [Etale a'] [Etale a] [Etale b'] [Etale b] (w₁ : a' ≫ r = r' ≫ a)
    (w₂ : b' ≫ r' = r'' ≫ b) (w : (b' ≫ a') ≫ r = r'' ≫ (b ≫ a))
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (restrCompPlusIso b a).hom.app ((derivedPush r).obj K) ≫ (restrBaseChange w).app K =
      (pullPlus (restr b)).map ((restrBaseChange w₁).app K) ≫
        (restrBaseChange w₂).app ((pullPlus (restr a')).obj K) ≫
          (derivedPush r'').map ((restrCompPlusIso b' a').hom.app K) := by
  refine mateEquiv_symm_hcomp_conjugate_app (restrDerivedAdj a') (restrDerivedAdj a) (restrDerivedAdj b')
    (restrDerivedAdj b) (restrDerivedAdj (b' ≫ a')) (restrDerivedAdj (b ≫ a))
    (derivedPushExchange w₁).hom (derivedPushExchange w₂).hom (derivedPushExchange w).hom
    (derivedPushCompositionNatIso b' a').hom (derivedPushCompositionNatIso b a).hom
    (restrCompPlusIso b' a').hom (restrCompPlusIso b a).hom ?_ ?_ ?_ K
  · rw [restrCompPlusIso, conjugateIsoEquiv_symm_apply_hom, Equiv.apply_symm_apply]
  · rw [restrCompPlusIso, conjugateIsoEquiv_symm_apply_hom, Equiv.apply_symm_apply]
  · rw [derivedPushExchange_hom_eq, derivedPushExchange_hom_eq, derivedPushExchange_hom_eq]
    exact pseudofunctorExchange_hcomp (D := fun X ↦ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
      (P := fun m ↦ derivedPush m) (c := fun f g ↦ derivedPushCompositionNatIso f g)
      (fun r q p ↦ derivedPushCompositionNatIso_assoc r q p) w₁ w₂ w

end WeilConjectures.Etale
end

end
