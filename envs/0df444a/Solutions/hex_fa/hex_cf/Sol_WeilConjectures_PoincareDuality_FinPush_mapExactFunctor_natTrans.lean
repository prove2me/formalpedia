-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FinPush.mapExactFunctor_natTrans
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:15.092807+00:00
-- url     : https://prove2.me/submissions/019d05a6-af3c-46f5-ade0-6deffab4b82d

import Mathlib
import Definitions.hex_5e.hex_a9.Def_WeilConjectures_Etale_ExtMapFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FinPush.mapExactFunctor_natTrans`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.FinPush

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

/-- Exact functors on Ext classes are natural -/
theorem _root_.solution [EnoughInjectives C] (α : F ⟶ F') {X Y : C} {n : ℕ}
    (x : Ext X Y n) :
    (x.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n) =
      (Ext.mk₀ (α.app X)).comp (x.mapExactFunctor F') (zero_add n) := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      α.naturality]
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass]
    have hnat := ((ExtMap.injSeq_shortExact Y).map_of_exact F).extClass_naturality
      ((ExtMap.injSeq_shortExact Y).map_of_exact F') (ShortComplex.mapNatTrans (ExtMap.injSeq Y) α)
    have h3 := Ext.comp_assoc_of_third_deg_zero (x'.mapExactFunctor F)
      ((ExtMap.injSeq_shortExact Y).map_of_exact F).extClass (Ext.mk₀ (α.app Y)) rfl
    have h2 := Ext.comp_assoc_of_second_deg_zero (x'.mapExactFunctor F)
      (Ext.mk₀ (α.app (cokernel (Injective.ι Y))))
      ((ExtMap.injSeq_shortExact Y).map_of_exact F').extClass rfl
    have h1 := Ext.comp_assoc (Ext.mk₀ (α.app X)) (x'.mapExactFunctor F')
      ((ExtMap.injSeq_shortExact Y).map_of_exact F').extClass (zero_add n) rfl
      (show 0 + n + 1 = n + 1 by omega)
    refine h3.trans ?_
    erw [hnat]
    refine h2.symm.trans ?_
    rw [ih x']
    exact h1

end Gen

end WeilConjectures.PoincareDuality.FinPush
end

end
