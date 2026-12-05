-- Prove2me | solution 1 for WeilConjectures.Etale.EtaleTransposition.compactPairing_etaleRestrict_transpose
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:12:54.041097+00:00
-- url     : https://prove2.me/submissions/b839f504-02b7-4f99-89ff-b2064f841e74

import Mathlib
import Definitions.hex_5e.hex_a9.Def_WeilConjectures_Etale_ExtMapFunctor
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_26.hex_e1.Thm_WeilConjectures_Etale_EtaleTransposition_compactPairing_etaleRestrict_reading

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.EtaleTransposition.compactPairing_etaleRestrict_transpose`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

end WeilConjectures.PoincareDuality.FinPush
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale.EtaleTransposition

universe w v u

private theorem transposition_core {C D : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    [EnoughInjectives C] [Category.{v} D] [Abelian D] [HasExt.{w} D]
    (Φ : C ⥤ C) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (ε : Φ ⟶ 𝟭 C)
    (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {A B : C} {r s n : ℕ} (h : r + s = n) (x : Ext A B s) {P0 : D}
    (y : Ext P0 (H.obj (Φ.obj A)) r) :
    (y.comp ((x.mapExactFunctor Φ).mapExactFunctor H) h).comp
        (Ext.mk₀ (H.map (ε.app B))) (add_zero n) =
      (y.comp (Ext.mk₀ (H.map (ε.app A))) (add_zero r)).comp (x.mapExactFunctor H) h := by
  have key : (x.mapExactFunctor Φ).comp (Ext.mk₀ (ε.app B)) (add_zero s) =
      (Ext.mk₀ (ε.app A)).comp x (zero_add s) := by
    rw [FinPush.mapExactFunctor_natTrans Φ (𝟭 C) ε x, FinPush.mapExactFunctor_id]
  have key' := congrArg (fun t => t.mapExactFunctor H) key
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at key'
  rw [Ext.comp_assoc_of_third_deg_zero, key', Ext.comp_assoc_of_second_deg_zero]

end WeilConjectures.Etale.EtaleTransposition

open WeilConjectures.Etale.EtaleTransposition in
open WeilConjectures WeilConjectures.Etale WeilConjectures.Etale.EtaleTransposition in

/-- Transposition of étale restriction and the étale trace under the compact pairing -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {P W U : Scheme.{0}} (a : W ⟶ P) [Etale a] (u : U ⟶ W) [Etale u]
    {G : SmallEtaleAbelianSheaf W} {r s n : ℕ} (h : r + s = n)
    (Tr : SmallEtaleCohomology P ((shriek a).obj (qSh ℓ W)) n →+ QlZl ℓ)
    (x : Ext G (qSh ℓ W) s)
    (y : SmallEtaleCohomology P ((shriek (u ≫ a)).obj ((restr u).obj G)) r) :
    WeilConjectures.Etale.EtaleTransposition.compactPairing ℓ (u ≫ a) h
        (WeilConjectures.Etale.EtaleTransposition.etaleTopTrace ℓ a u Tr)
        (WeilConjectures.Etale.EtaleTransposition.etaleRestrictExt ℓ u x) y =
      WeilConjectures.Etale.EtaleTransposition.compactPairing ℓ a h Tr x
        (WeilConjectures.Etale.EtaleTransposition.compactEtaleTrace a u G r y) := by
  rw [compactPairing_etaleRestrict_reading]
  unfold compactPairing compactEtaleTrace etaleShriekTrace
  simp only [AddMonoidHom.comp_apply, Sheaf.H.map_apply]
  congr 1
  rw [← WeilConjectures.Etale.mapExactFunctor_functor_comp (restr u) (shriek u)]
  exact transposition_core (restr u ⋙ shriek u) (shriekAdj u).counit (shriek a) h x
    (y.comp (Ext.mk₀ ((shriekCompIso u a).hom.app ((restr u).obj G))) (add_zero r))
end

end
