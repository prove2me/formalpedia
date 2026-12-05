-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.unit_traceComponent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:46.602118+00:00
-- url     : https://prove2.me/submissions/6af7c46f-f637-453a-9e44-51735e64fe84

import Mathlib
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.unit_traceComponent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {K : Type u} [Field K] [IsAlgClosed K]

variable (s : Spec (.of K) ⟶ Y)

/-- Each stalk component of the unit is the identity -/
@[reassoc]
theorem _root_.solution (F : SmallEtaleAbelianSheaf Y) (t : FibPt f s) :
    (Scheme.pointSmallEtale s).sheafFiber.map
      ((smallEtalePullbackPushforwardAdjunction f).unit.app F) ≫
      traceComponent f s F t = 𝟙 _ := by
  rcases t with ⟨t, ht⟩
  subst s
  let η := (Scheme.pointSmallEtale (t ≫ f)).sheafFiber.map
    ((smallEtalePullbackPushforwardAdjunction f).unit.app F)
  let m := stalkMap f (t ≫ f) ((smallEtalePullback f).obj F) ⟨t, rfl⟩
  let e := (sheafFiberPullbackIso f t).app F
  change η ≫ m ≫ e.inv = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h ↦ h ≫ e.inv) (unit_stalkMap f t F)).trans e.hom_inv_id)

variable [IsFinite f]

end WeilConjectures.Etale.TraceFlat
end

end
