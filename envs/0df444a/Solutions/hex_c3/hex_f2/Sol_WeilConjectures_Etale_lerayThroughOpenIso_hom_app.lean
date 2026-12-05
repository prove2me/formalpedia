-- Prove2me | solution 1 for WeilConjectures.Etale.lerayThroughOpenIso_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:16.803157+00:00
-- url     : https://prove2.me/submissions/4087befe-38aa-488c-9105-bbf319a620aa

import Mathlib
import Definitions.hex_31.hex_10.Def_WeilConjectures_Etale_LerayThroughOpenIsoHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayThroughOpenIso_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram derivedPushCompositionNatIso lerayOpenExchangeNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.l2dShriekFiniteLimits

set_option backward.isDefEq.respectTransparency.types false in

/-- Components of the passage through an open subset -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y)
    (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k : Y ⟶ Q)
    [IsOpenImmersion k] (H : IsPullback t s b k) (v : X ⟶ T) [IsOpenImmersion v]
    (q : Q ⟶ S) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (x : D) :
    (lerayThroughOpenIso t s b hb k H v q E hE).hom.app x =
      (derivedPushCompositionNatIso b q).hom.app ((pullPlus (shriek (v ≫ t))).obj (E.obj x)) ≫
        (derivedPush q).map ((lerayOpenExchangeNatIso t s b hb k H v E hE).inv.app x) := by
  simp only [lerayThroughOpenIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, Category.comp_id, Category.id_comp,
    Functor.map_id]
  exact congrArg _ (congrArg _ (Category.comp_id _))

end WeilConjectures.Etale
end

end
