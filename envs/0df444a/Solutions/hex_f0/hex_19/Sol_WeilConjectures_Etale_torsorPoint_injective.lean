-- Prove2me | solution 1 for WeilConjectures.Etale.torsorPoint_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:24.781851+00:00
-- url     : https://prove2.me/submissions/da773805-f134-4072-b3ea-780cfcdbf78c

import Mathlib
import Definitions.hex_7f.hex_85.Def_WeilConjectures_Etale_TorsorRingSimplyTransitiveDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.torsorPoint_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {S : Type} [CommRing S] {M : Type*} [AddCommGroup M]

/-- `torsorPoint` is injective -/
theorem _root_.solution (P : FEtTorsor (Spec (.of S)) M) [IsAffine P.E] {Ω : Type}
    [CommRing Ω] {φ ψ : Γ(P.E, ⊤) →+* Ω} (h : torsorPoint P φ = torsorPoint P ψ) : φ = ψ := by
  have h' := congrArg (· ≫ P.E.isoSpec.hom) h
  simp only [torsorPoint, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  have := Spec.map_injective h'
  exact congrArg CommRingCat.Hom.hom this

end WeilConjectures.Etale
end

end
