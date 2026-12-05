-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.genericLift_appTop
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:18.500716+00:00
-- url     : https://prove2.me/submissions/07f02ab4-93eb-43fb-870e-6b6bccaaca64

import Mathlib
import Definitions.hex_a0.hex_bb.Def_WeilConjectures_HigherDirectImage_CurveDivGerm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.genericLift_appTop`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

variable [IsIntegral X]

/-- The generic point and the function attached to a section -/
theorem _root_.solution (V : X.Opens) (t : Γ(V.toScheme, ⊤)) (hη : genericPoint X ∈ V) :
    (Scheme.ΓSpecIso X.functionField).hom ((V.fromSpecStalkOfMem _ hη).appTop t) =
      funcOf V t hη := by
  rw [Scheme.Opens.fromSpecStalkOfMem, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    Scheme.fromSpecStalk_appTop]
  simp only [CommRingCat.comp_apply]
  rw [appTop_SpecMap_apply]
  erw [(Spec _).presheaf.map_id]
  have h : inv (V.ι.stalkMap ⟨_, hη⟩) = (V.stalkIso ⟨_, hη⟩).hom := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← Scheme.Opens.stalkIso_inv, Iso.inv_hom_id]
  rw [CommRingCat.id_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  erw [h, ← CommRingCat.comp_apply, Scheme.Opens.germ_stalkIso_hom]
  rfl

variable {k : Type} [Field k] [IsAlgClosed k] (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

end WeilConjectures.HigherDirectImage.Curve
end

end
