-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.pullback_forgetSupport_transferCoeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:25.721796+00:00
-- url     : https://prove2.me/submissions/8e08e395-ae59-45b5-a438-ea17ad3e7dcc

import Mathlib
import Definitions.hex_bb.hex_a2.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransfer
import Theorems.hex_68.hex_08.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_muRestriction_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.pullback_forgetSupport_transferCoeff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

local notation "PB" => smallEtalePullback

private theorem co_Y {Y P : Scheme.{0}} (jY : Y ⟶ P) [IsOpenImmersion jY] (n : ℕ)
    [IsIso (muRestriction jY n)] :
    (PB jY).map ((shriek jY).map ((asIso (muRestriction jY n)).inv ≫
        ((restrIsoPullback jY).app (mu P n)).inv) ≫ (shriekAdj jY).counit.app (mu P n)) ≫
      muRestriction jY n =
    (restrIsoPullback jY).inv.app ((shriek jY).obj (mu Y n)) ≫ inv ((shriekAdj jY).unit.app (mu Y n)) := by
  let α := (asIso (muRestriction jY n)).inv ≫ ((restrIsoPullback jY).app (mu P n)).inv
  let g := (shriek jY).map α ≫ (shriekAdj jY).counit.app (mu P n)
  have hR : (PB jY).map g = (restrIsoPullback jY).inv.app _ ≫ (restr jY).map g ≫
      (restrIsoPullback jY).hom.app (mu P n) := (NatIso.naturality_1 (restrIsoPullback jY) g).symm
  have h1 : (shriekAdj jY).unit.app (mu Y n) ≫ (restr jY).map ((shriek jY).map α) =
      α ≫ (shriekAdj jY).unit.app ((restr jY).obj (mu P n)) := ((shriekAdj jY).unit.naturality α).symm
  have h2 : (shriekAdj jY).unit.app ((restr jY).obj (mu P n)) ≫
      (restr jY).map ((shriekAdj jY).counit.app (mu P n)) = 𝟙 _ :=
    (shriekAdj jY).right_triangle_components (mu P n)
  have hα : α ≫ (restrIsoPullback jY).hom.app (mu P n) ≫ muRestriction jY n = 𝟙 _ := by
    simp only [α, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app_assoc, asIso_inv, IsIso.inv_hom_id]
  have key : (restr jY).map g ≫ (restrIsoPullback jY).hom.app (mu P n) ≫ muRestriction jY n =
      inv ((shriekAdj jY).unit.app (mu Y n)) := by
    apply IsIso.eq_inv_of_hom_inv_id
    change (shriekAdj jY).unit.app (mu Y n) ≫ (restr jY).map ((shriek jY).map α ≫
      (shriekAdj jY).counit.app (mu P n)) ≫ _ ≫ _ = _
    rw [Functor.map_comp, Category.assoc, reassoc_of% h1, reassoc_of% h2, hα]
  change (PB jY).map g ≫ muRestriction jY n = _
  rw [hR, Category.assoc, Category.assoc, key]

/-- The transfer coefficients are the pullback of forgetting supports -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (j : X ⟶ Q) (p : Q ⟶ P) (h : j ≫ p = u ≫ jY)
    (c : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) [IsIso (muRestriction jY n)] :
    (smallEtalePullback (j ≫ p)).map ((shriek jY).map ((asIso (muRestriction jY n)).inv ≫
        ((restrIsoPullback jY).app (mu P n)).inv) ≫ (shriekAdj jY).counit.app (mu P n)) ≫
      muRestriction (j ≫ p) n = transferCoeff u jY j p h n := by
  let fs := (shriek jY).map ((asIso (muRestriction jY n)).inv ≫
    ((restrIsoPullback jY).app (mu P n)).inv) ≫ (shriekAdj jY).counit.app (mu P n)
  have key : ∀ (f : X ⟶ P) (hf : f = u ≫ jY), (PB f).map fs ≫ muRestriction f n =
      eqToHom (congrArg (fun f ↦ (PB f).obj ((shriek jY).obj (mu Y n))) hf) ≫
        (smallEtalePullbackComp u jY).hom.app _ ≫
        (PB u).map ((restrIsoPullback jY).inv.app _ ≫ inv ((shriekAdj jY).unit.app (mu Y n))) ≫
        muRestriction u n := by
    rintro f rfl
    rw [eqToHom_refl, Category.id_comp]
    have hc' : muRestriction (u ≫ jY) n = (smallEtalePullbackComp u jY).hom.app (mu P n) ≫
        (PB u).map (muRestriction jY n) ≫ muRestriction u n := by
      rw [← q2_muRestriction_comp jY u c n hn, Iso.hom_inv_id_app_assoc]
    have hN : (PB (u ≫ jY)).map fs ≫ (smallEtalePullbackComp u jY).hom.app (mu P n) =
        (smallEtalePullbackComp u jY).hom.app _ ≫ (PB u).map ((PB jY).map fs) :=
      (smallEtalePullbackComp u jY).hom.naturality fs
    rw [hc', reassoc_of% hN, ← Functor.map_comp_assoc, co_Y jY n]
  exact key (j ≫ p) h

end WeilConjectures.CurveTrace.Nonreduced
end

end
