-- Prove2me | solution 1 for GlobalTheory.LatValUnr.prime_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:13:11.539379+00:00
-- url     : https://prove2.me/submissions/e206d677-42f7-4d99-8479-96b408235fd7

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr
theorem solution {A : Type} [CommRing A] {v : Ideal A} (hv : v.IsPrime) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpv : (p : A) ∈ v) (hqv : (q : A) ∈ v) : p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1 : (1 : A) ∈ v := by
    have := congrArg (Int.cast : ℤ → A) hab
    push_cast at this
    rw [← this]
    exact v.add_mem (v.mul_mem_left _ hpv) (v.mul_mem_left _ hqv)
  exact hv.ne_top ((Ideal.eq_top_iff_one v).mpr h1)
