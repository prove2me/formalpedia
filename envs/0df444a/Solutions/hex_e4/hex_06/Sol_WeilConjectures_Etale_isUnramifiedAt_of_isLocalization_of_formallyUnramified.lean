-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_of_isLocalization_of_formallyUnramified
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:10.033324+00:00
-- url     : https://prove2.me/submissions/05bb124f-e927-493a-854a-fa511e09c72b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_of_isLocalization_of_formallyUnramified`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Unramifiedness from a formally unramified localization -/
theorem _root_.solution
    {O W S : Type*} [CommRing O] [CommRing W] [CommRing S] [Algebra O W] [Algebra O S]
    [Algebra W S] [IsScalarTower O W S] (T : Submonoid W) [IsLocalization T S]
    [Algebra.FormallyUnramified O S]
    (Q : Ideal W) [Q.IsPrime] (hQ : Disjoint (T : Set W) Q) : Algebra.IsUnramifiedAt O Q := by
  let Q' : Ideal S := Q.map (algebraMap W S)
  have hQ' : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint T S Q inferInstance hQ
  have hcomap : Q'.comap (algebraMap W S) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint T S (I := Q) inferInstance hQ

  have hloc : IsLocalization Q.primeCompl (Localization.AtPrime Q') := by
    have h0 : IsLocalization (Q'.comap (algebraMap W S)).primeCompl (Localization.AtPrime Q') :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T _ Q'
    have hsub : (Q'.comap (algebraMap W S)).primeCompl = Q.primeCompl := by
      ext x; rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    exact hsub ▸ h0
  let ψ : Localization.AtPrime Q ≃ₐ[W] Localization.AtPrime Q' :=
    IsLocalization.algEquiv Q.primeCompl _ _
  have : Algebra.FormallyUnramified O (Localization.AtPrime Q') := inferInstance
  exact Algebra.FormallyUnramified.of_equiv (ψ.symm.restrictScalars O)

end WeilConjectures.Etale

end
