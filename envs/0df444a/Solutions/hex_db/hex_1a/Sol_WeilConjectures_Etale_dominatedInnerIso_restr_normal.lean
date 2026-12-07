-- Prove2me | solution 1 for WeilConjectures.Etale.dominatedInnerIso_restr_normal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:57.745764+00:00
-- url     : https://prove2.me/submissions/8574f1af-ef65-466d-a5b5-de977a30cc07

import Mathlib
import Definitions.hex_c7.hex_8e.Def_WeilConjectures_Etale_LerayDominatedNatIsoCocycleDefs
import Theorems.hex_bf.hex_53.Thm_WeilConjectures_Etale_dominatedInnerIso_restr
import Theorems.hex_fc.hex_5c.Thm_WeilConjectures_Etale_lerayOpenRestrict_id_normalize

attribute [local instance] WeilConjectures.Etale.sq1ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.dominatedInnerIso_restr_normal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)

open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram derivedPushOpenBaseChangeNatIso openShriekUnitNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction

section Lectures

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P T S : Scheme.{0}}
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (a : T ⟶ P)
  [IsProper a]
  (ha : LocallyProjective K a)
  (u : X ⟶ T)
  [IsOpenImmersion u]
  (H : IsPullback u (𝟙 X) a j)
  {D : Type*}
  [Category* D]
  (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

/-- Restriction of the inner dominated comparison to the open part -/
theorem _root_.solution (x : D) :
    (pullPlus (restr j)).map ((dominatedInnerIso j a ha u H E hE).hom.app x) =
      (derivedPushOpenBaseChangeNatIso u (𝟙 X) a j H).hom.app ((pullPlus (shriek u)).obj (E.obj x)) ≫
        (pushIdPlus X).hom.app ((pullPlus (restr u)).obj ((pullPlus (shriek u)).obj (E.obj x))) ≫
        (openShriekUnitNatIso u).inv.app (E.obj x) ≫ (oSA j).unit.app (E.obj x) := by
  rw [dominatedInnerIso_restr]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  exact lerayOpenRestrict_id_normalize j a u H (E.obj x)

end Lectures

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P S T₁ T₃ : Scheme.{0}}
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (a₁ : T₁ ⟶ P)
  [IsProper a₁]
  (u₁ : X ⟶ T₁)
  [IsOpenImmersion u₁]
  (r : T₃ ⟶ T₁)
  [IsProper r]
  (u₃ : X ⟶ T₃)
  [IsOpenImmersion u₃]
  [IsProper (r ≫ a₁)]
  {D : Type*}
  [Category* D]
  (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

end WeilConjectures.Etale
end

end
