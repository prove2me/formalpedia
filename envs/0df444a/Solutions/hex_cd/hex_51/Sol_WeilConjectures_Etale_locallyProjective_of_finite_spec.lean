-- Prove2me | solution 1 for WeilConjectures.Etale.locallyProjective_of_finite_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:48:58.536175+00:00
-- url     : https://prove2.me/submissions/314db85c-809b-4d4f-8a63-37f85d6c8f9a

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.locallyProjective_of_finite_spec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.Etale

/-- A finite morphism to the spectrum of a finitely generated algebra is locally projective -/
theorem _root_.solution (K : Type) [Field K] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {Z : Scheme.{0}} (f : Z ⟶ Spec (.of B)) [IsFinite f] :
    LocallyProjective K f := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec B 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of B))) f 0
    (inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec B 0)) (IsIso.inv_hom_id _)
  have : IsClosedImmersion ιZ := hZ
  exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K B f m ιZ
    (by rw [hZπ, Category.comp_id])

end WeilConjectures.Etale
end

end
