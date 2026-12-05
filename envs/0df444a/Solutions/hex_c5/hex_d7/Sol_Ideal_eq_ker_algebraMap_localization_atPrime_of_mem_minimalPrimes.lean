-- Prove2me | solution 1 for Ideal.eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:56.642638+00:00
-- url     : https://prove2.me/submissions/d2ed49a8-3118-472a-895f-378611fa8f1e

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Ideal.eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

private theorem ker_algebraMap_atPrime_le {B : Type*} [CommRing B] (Q : Ideal B) [Q.IsPrime]
    (p : Ideal B) [p.IsPrime] (hpQ : p ≤ Q) :
    RingHom.ker (algebraMap B (Localization.AtPrime Q)) ≤ p := by
  intro x hx
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff Q.primeCompl] at hx
  obtain ⟨t, ht⟩ := hx
  have htp : (t : B) ∉ p := fun h => t.2 (hpQ h)
  have hmem : (t : B) * x ∈ p := by rw [ht]; exact p.zero_mem
  exact (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left htp

/-- A minimal prime is the kernel of localization at a prime above it -/
theorem _root_.solution
    {B : Type*} [CommRing B] (Q : Ideal B) [Q.IsPrime] [IsDomain (Localization.AtPrime Q)]
    {p : Ideal B} (hp : p ∈ minimalPrimes B) (hpQ : p ≤ Q) :
    p = RingHom.ker (algebraMap B (Localization.AtPrime Q)) := by
  have : p.IsPrime := hp.1.1
  have hK : (RingHom.ker (algebraMap B (Localization.AtPrime Q))).IsPrime := RingHom.ker_isPrime _
  have hle := ker_algebraMap_atPrime_le Q p hpQ
  exact le_antisymm (hp.2 ⟨hK, bot_le⟩ hle) hle

end
