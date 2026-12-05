-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_integralClosure_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:55.924075+00:00
-- url     : https://prove2.me/submissions/ed4aa98f-281f-426a-bdf1-72468adbbe0b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_integralClosure_of_isIntegral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Integral closure commutes with localization (integral case) -/
theorem _root_.solution
    {R Rₘ D : Type*} [CommRing R] [CommRing Rₘ] [CommRing D] (M : Submonoid R)
    [Algebra R Rₘ] [IsLocalization M Rₘ] [Algebra R D] [Algebra Rₘ D] [IsScalarTower R Rₘ D]
    [Algebra.IsIntegral Rₘ D] :
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R D) M) D where
  map_units := by
    rintro ⟨_, m, hm, rfl⟩
    have hu : IsUnit (algebraMap R Rₘ m) := IsLocalization.map_units Rₘ ⟨m, hm⟩
    have := hu.map (algebraMap Rₘ D)
    rwa [← IsScalarTower.algebraMap_apply] at this
  surj := by
    intro x
    obtain ⟨⟨m, hm⟩, hx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M (Rₘ := Rₘ) x
      (Algebra.IsIntegral.isIntegral x)
    refine ⟨(⟨m • x, hx⟩, ⟨algebraMap R _ m, m, hm, rfl⟩), ?_⟩
    change x * algebraMap R D m = m • x
    rw [Algebra.smul_def, mul_comm]
  exists_of_eq := by
    intro a b h
    exact ⟨1, by simpa using Subtype.ext h⟩

end WeilConjectures.Etale

end
