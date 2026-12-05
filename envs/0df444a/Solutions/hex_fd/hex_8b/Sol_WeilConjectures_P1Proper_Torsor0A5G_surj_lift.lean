-- Prove2me | solution 1 for WeilConjectures.P1Proper.Torsor0A5G.surj_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:31.444069+00:00
-- url     : https://prove2.me/submissions/e8d362b1-6fbf-4d16-914a-674c32a88909

import Mathlib
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Definitions.hex_6b.hex_40.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCoversComplement
import Definitions.hex_40.hex_42.Def_WeilConjectures_P1Proper_Torsor0A5GBasic
import Definitions.hex_a0.hex_66.Def_WeilConjectures_P1Proper_Torsor0A5GLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.Torsor0A5G.surj_lift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.Torsor0A5G

open FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u v

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f]
  {M : Type v} [AddCommGroup M]
  {E : Scheme.{u}} (p : E ⟶ X) [IsFinite p] [AlgebraicGeometry.Etale p]
  (Q : FEtTorsor (fibre f) M) (e : pullback p (fibreι f) ≅ Q.E)
  (he : e.hom ≫ Q.p = fibreMap f p)

include he in
/-- The lifted torsor is surjective -/
theorem _root_.solution : Function.Surjective p.base := by
  by_contra hns
  have hC : IsClosed (Set.range p.base)ᶜ := p.isOpenMap.isOpen_range.isClosed_compl
  have hne : (Set.range p.base)ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    exact hns (Set.range_eq_univ.1 h)
  obtain ⟨w, hw⟩ := exists_fibre_mem f _ hC hne
  obtain ⟨q, hq⟩ := Q.surj w
  apply hw
  refine ⟨(pullback.fst p (fibreι f)) (e.inv q), ?_⟩
  have h1 := congrArg (fun φ ↦ φ (e.inv q)) (pullback.condition (f := p) (g := fibreι f))
  have h2 := congrArg (fun φ ↦ φ q) (inv_fibreMap f p Q e he)
  simp only [Scheme.Hom.comp_apply] at h1 h2
  rw [h1, show (pullback.snd p (fibreι f)) (e.inv q) = Q.p q from h2, hq]

end WeilConjectures.P1Proper.Torsor0A5G
end

end
