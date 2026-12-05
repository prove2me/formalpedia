-- Prove2me | solution 1 for WeilConjectures.Etale.exists_finite_locallyProjective_model_of_etale_affine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:17.149648+00:00
-- url     : https://prove2.me/submissions/75b90e8d-1740-4537-9db3-f2a4d0ced91d

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_3b.hex_2a.Thm_WeilConjectures_Etale_exists_finite_model_of_etale_affine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_finite_locallyProjective_model_of_etale_affine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (Model)

namespace WeilConjectures.Etale

/-- An étale map from an affine scheme to an affine base of finite type has a finite locally projective model -/
theorem _root_.solution (K : Type) [Field K] (R : Type) [CommRing R]
    [Algebra K R] [Algebra.FiniteType K R] {X : Scheme.{0}} [IsAffine X] (u : X ⟶ Spec (.of R)) [Etale u] :
    ∃ m : Model u, IsFinite m.p ∧ LocallyProjective K m.p := by
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨m, hm⟩ := exists_finite_model_of_etale_affine (R := .of R) u
  refine ⟨m, hm, ?_⟩
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec R 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  let e := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec R 0)
  have : IsProper (m.p ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
  obtain ⟨k, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of R))) m.p 0 e (by simp [e])
  have : IsClosedImmersion ιZ := hZ
  exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K R m.p k ιZ
    (by rw [hZπ, Category.comp_id])

end WeilConjectures.Etale
end

end
