-- Prove2me | solution 1 for WeilConjectures.Etale.integralClosure_finite_of_finite_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:14.151131+00:00
-- url     : https://prove2.me/submissions/c338d684-98e8-4474-a4b5-c55970a2a81a

import Mathlib
import Theorems.hex_f3.hex_72.Thm_WeilConjectures_Etale_etale_quotient_minimalPrime
import Theorems.hex_69.hex_bb.Thm_WeilConjectures_Etale_integralClosure_finite_and_exists_isEtaleAt
import Theorems.hex_16.hex_11.Thm_WeilConjectures_Etale_minimalPrimes_of_finite_etale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.integralClosure_finite_of_finite_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open scoped nonZeroDivisors

namespace WeilConjectures.Etale

/-- Finiteness of the integral closure in a finite étale generic algebra -/
theorem _root_.solution (A B BF Y : Type) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra A B]
    [FaithfulSMul A B] [CommRing BF] [Algebra B BF]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) BF]
    [CommRing Y] [Algebra B Y] [Algebra BF Y] [IsScalarTower B BF Y] [Module.Finite BF Y]
    [Algebra.Etale BF Y] :
    Module.Finite B (integralClosure B Y) := by
  classical
  have hM : Algebra.algebraMapSubmonoid B A⁰ ≤ B⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero ha
      (FaithfulSMul.algebraMap_injective A B (h.trans (map_zero _).symm))
  haveI : IsDomain BF := IsLocalization.isDomain_of_le_nonZeroDivisors (S := BF) hM
  haveI : IsNoetherianRing BF :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B A⁰) BF inferInstance
  haveI : IsIntegrallyClosed BF := isIntegrallyClosed_of_isLocalization (R := B) (S := BF) _ hM

  obtain ⟨hfin, hred, -, -⟩ := minimalPrimes_of_finite_etale BF Y
  haveI : Finite (minimalPrimes Y) := hfin.to_subtype
  have hfinq : ∀ q : minimalPrimes Y, Module.Finite B (integralClosure B (Y ⧸ (q : Ideal Y))) := by
    intro q
    haveI : (q : Ideal Y).IsPrime := q.2.1.1
    obtain ⟨_, _⟩ := etale_quotient_minimalPrime BF Y q q.2
    exact (integralClosure_finite_and_exists_isEtaleAt A B BF (Y ⧸ (q : Ideal Y))).1

  let φq : ∀ q : minimalPrimes Y, integralClosure B Y →ₐ[B] integralClosure B (Y ⧸ (q : Ideal Y)) :=
    fun q ↦ ((Ideal.Quotient.mkₐ B (q : Ideal Y)).comp (integralClosure B Y).val).codRestrict _
      fun x ↦ x.2.map (Ideal.Quotient.mkₐ B (q : Ideal Y))
  let φ : integralClosure B Y →ₗ[B] ∀ q : minimalPrimes Y, integralClosure B (Y ⧸ (q : Ideal Y)) :=
    LinearMap.pi fun q ↦ (φq q).toLinearMap
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hmem : (x : Y) ∈ sInf (minimalPrimes Y) := by
      rw [Ideal.mem_sInf]
      intro q hq
      have := congrArg Subtype.val (congrFun hx ⟨q, hq⟩)
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have h0 : sInf (minimalPrimes Y) = ⊥ := by
      rw [minimalPrimes, Ideal.sInf_minimalPrimes]
      exact (nilradical_eq_zero Y : nilradical Y = ⊥)
    rw [h0, Ideal.mem_bot] at hmem
    exact Subtype.ext hmem
  haveI : ∀ q : minimalPrimes Y, IsNoetherian B (integralClosure B (Y ⧸ (q : Ideal Y))) :=
    fun q ↦ haveI := hfinq q; isNoetherian_of_isNoetherianRing_of_finite _ _
  haveI : IsNoetherian B (integralClosure B Y) := isNoetherian_of_injective φ hinj
  infer_instance

end WeilConjectures.Etale
end

end
