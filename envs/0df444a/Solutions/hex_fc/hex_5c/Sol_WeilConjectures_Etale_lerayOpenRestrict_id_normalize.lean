-- Prove2me | solution 1 for WeilConjectures.Etale.lerayOpenRestrict_id_normalize
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:00:59.083164+00:00
-- url     : https://prove2.me/submissions/7fd2932f-3ade-4eba-b1a3-2a957da62839

import Mathlib
import Theorems.hex_64.hex_7a.Thm_WeilConjectures_Etale_lerayOpenRestrict_hom_app
import Theorems.hex_e0.hex_fb.Thm_WeilConjectures_Etale_pullPlusShriekComp_id_left

attribute [local instance] WeilConjectures.Etale.sq1eShriekLimits WeilConjectures.Etale.sq1dShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayOpenRestrict_id_normalize`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)

open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.o3bc5gDefShriekLimits

set_option backward.isDefEq.respectTransparency.types false in
theorem shriekPushId_eq (X : Scheme.{0}) :
    WeilConjectures.PoincareDuality.TraceFK.shriekPushId X =
      Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫ Functor.leftUnitor _ ≪≫
        pushIdPlus X :=
  rfl

variable {X P S X' P' S' : Scheme.{0}}
  {j : X ⟶ P}
  [IsOpenImmersion j]
  {j' : X' ⟶ P'}
  [IsOpenImmersion j']

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb derivedPushOpenBaseChangeNatIso openShriekUnitNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict
local notation "sPI" => WeilConjectures.PoincareDuality.TraceFK.shriekPushId

/-- Normalization of the inner comparison through the derived open restriction -/
theorem _root_.solution {X P T : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (a : T ⟶ P) (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (restr j)).map (eqToHom (by simp only [Category.id_comp] :
        (lerayShriekAb u a).obj M = (lerayShriekAb ((𝟙 X) ≫ u) a).obj M)) ≫
        (lOR u (𝟙 X) a j H (𝟙 X)).hom.app M ≫ (sPI X).hom.app M =
      (derivedPushOpenBaseChangeNatIso u (𝟙 X) a j H).hom.app ((pullPlus (shriek u)).obj M) ≫
        (pushIdPlus X).hom.app ((pullPlus (restr u)).obj ((pullPlus (shriek u)).obj M)) ≫
        (openShriekUnitNatIso u).inv.app M := by
  have h' : (pullPlus (shriek u)).obj M = (pullPlus (shriek (𝟙 X ≫ u))).obj M := by
    simp only [Category.id_comp]
  have e1 : (pullPlus (restr j)).map (eqToHom (by simp only [Category.id_comp] :
        (lerayShriekAb u a).obj M = (lerayShriekAb ((𝟙 X) ≫ u) a).obj M)) ≫
        (derivedPushOpenBaseChangeNatIso u (𝟙 X) a j H).hom.app
          ((pullPlus (shriek (𝟙 X ≫ u))).obj M) =
      (derivedPushOpenBaseChangeNatIso u (𝟙 X) a j H).hom.app ((pullPlus (shriek u)).obj M) ≫
        (derivedPush (𝟙 X)).map ((pullPlus (restr u)).map (eqToHom h')) := by
    have n := (derivedPushOpenBaseChangeNatIso u (𝟙 X) a j H).hom.naturality (eqToHom h')
    simp only [Functor.comp_map] at n
    rw [← n]
    simp only [eqToHom_map]
  have key : (pullPlus (restr u)).map (eqToHom h') ≫
      (pullPlus (restr u)).map ((pPSC (𝟙 X) u).hom.app M) ≫
      (openShriekUnitNatIso u).inv.app ((pullPlus (shriek (𝟙 X))).obj M) ≫
      (shriekIdPlus X).hom.app M = (openShriekUnitNatIso u).inv.app M := by
    rw [← Functor.map_comp_assoc, pullPlusShriekComp_id_left]
    have n := (openShriekUnitNatIso u).inv.naturality ((shriekIdPlus X).inv.app M)
    simp only [Functor.comp_map, Functor.id_map] at n
    rw [reassoc_of% n, Iso.inv_hom_id_app]
    exact Category.comp_id _
  rw [lerayOpenRestrict_hom_app, shriekPushId_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Category.assoc]
  rw [reassoc_of% e1]
  congr 1
  have n := (pushIdPlus X).hom.naturality ((openShriekUnitNatIso u).inv.app M)
  simp only [Functor.id_map] at n
  have k2 := congrArg (derivedPush (𝟙 X)).map key
  simp only [Functor.map_comp] at k2
  erw [reassoc_of% k2, Category.id_comp]
  exact n

end WeilConjectures.Etale
end

end
