-- Prove2me | solution 1 for WeilConjectures.Etale.finite_H_const_smooth_affine_curve_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:37:48.682895+00:00
-- url     : https://prove2.me/submissions/1055495d-61ab-4efe-8034-6dcfc3f76704

import Mathlib
import Theorems.hex_b0.hex_a1.Thm_WeilConjectures_Etale_finite_H_const_of_integral_components
import Theorems.hex_7c.hex_4b.Thm_WeilConjectures_Etale_finite_H_mu_affine_curve
import Theorems.hex_12.hex_16.Thm_WeilConjectures_Etale_finite_constant_cohomology_of_finite_mu
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_H_const_smooth_affine_curve_of_isAlgClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Finiteness of étale cohomology of an affine smooth curve over an algebraically closed field -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsAffine X] (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (G : Type) [AddCommGroup G] [Finite G] (hOrder : (Nat.card G : k) ≠ 0) (q : ℕ) :
    Finite ((const X (AddCommGrpCat.of (ULift.{1} G))).H q) := by
  exact WeilConjectures.Etale.finite_H_const_of_integral_components c _ q
    (fun Z _ _ cZ _ ↦ WeilConjectures.Etale.finite_constant_cohomology_of_finite_mu cZ G hOrder q
      (fun m _ hm ↦ WeilConjectures.Etale.finite_H_mu_affine_curve cZ m hm q))
end

end
