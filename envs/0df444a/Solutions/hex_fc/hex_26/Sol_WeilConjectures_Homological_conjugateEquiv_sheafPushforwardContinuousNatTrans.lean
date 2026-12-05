-- Prove2me | solution 1 for WeilConjectures.Homological.conjugateEquiv_sheafPushforwardContinuousNatTrans
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:11.952299+00:00
-- url     : https://prove2.me/submissions/5b982a81-461d-4b0d-a782-80c5183cc097

import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Sites.Continuous

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.conjugateEquiv_sheafPushforwardContinuousNatTrans`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.Homological

variable {C D : Type*} [Category* C] [Category* D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (A : Type*) [Category* A]
  {F F' : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G')
  [F.IsContinuous J K] [F'.IsContinuous J K] [G.IsContinuous K J] [G'.IsContinuous K J]

/-- Conjugates of sheaf pushforwards along adjunctions of sites -/
theorem _root_.solution (τ : F ⟶ F') :
    conjugateEquiv (adj.sheafPushforwardContinuous (E := A) J K)
        (adj'.sheafPushforwardContinuous (E := A) J K)
        (Functor.sheafPushforwardContinuousNatTrans τ A J K) =
      Functor.sheafPushforwardContinuousNatTrans (conjugateEquiv adj' adj τ) A K J := by
  ext P U
  rw [conjugateEquiv_apply_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Adjunction.sheafPushforwardContinuous,
    Adjunction.whiskerLeft_unit_app_app, Functor.sheafPushforwardContinuousNatTrans_app_hom]
  simp [← Functor.map_comp, ← op_comp]

end WeilConjectures.Homological

end
