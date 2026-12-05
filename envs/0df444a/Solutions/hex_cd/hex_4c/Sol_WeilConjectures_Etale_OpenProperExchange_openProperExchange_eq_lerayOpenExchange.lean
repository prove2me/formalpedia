-- Prove2me | solution 1 for WeilConjectures.Etale.OpenProperExchange.openProperExchange_eq_lerayOpenExchange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:19:17.743769+00:00
-- url     : https://prove2.me/submissions/db6fac7b-6683-419b-94c4-f96d6f0acb47

import Mathlib
import Definitions.hex_6f.hex_35.Def_WeilConjectures_Etale_OpenProperExchange_OpenProperDerivedExchange
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.OpenProperExchange.openProperExchange_eq_lerayOpenExchange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayOpenExchangeNatIso)


namespace WeilConjectures.Etale.OpenProperExchange

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

set_option backward.isDefEq.respectTransparency.types false in

/-- The open–proper exchange of sheaves agrees with the Leray open exchange -/
theorem _root_.solution {k : Type} [Field k] [PerfectField k]
    {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) [IsProper g] (hg : LocallyProjective k g)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (hE : LerayLevelDiagram E) :
    openProperExchange jP r g jV H j E =
      (lerayOpenExchangeNatIso jP r g hg jV H j E hE).hom :=
  rfl

end WeilConjectures.Etale.OpenProperExchange
end

end
