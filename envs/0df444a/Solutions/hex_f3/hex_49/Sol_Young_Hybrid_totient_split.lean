-- Prove2me | solution 1 for Young.Hybrid.totient_split
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:33:04.772213+00:00
-- url     : https://prove2.me/submissions/998f7bf5-2007-4f33-bd57-7e5497b549f7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_cc.hex_ab.Thm_Young_Hybrid_kCompl_coprime
import Theorems.hex_24.hex_82.Thm_Young_Hybrid_kPart_coprime_kCompl
import Theorems.hex_3f.hex_5f.Thm_Young_Hybrid_kPart_mul_kCompl
import Theorems.hex_85.hex_e8.Thm_Young_Hybrid_kPart_pos
import Theorems.hex_4c.hex_ea.Thm_Young_Hybrid_prime_dvd_of_dvd_kPart
import Mathlib

/-!
# Character detection and primitive reduction (blueprint, Prop. 5.5, Step 6)

After the divisor switch the modulus is `r = r₀ r₁` with `r₀ ∣ (k g)^∞` and `(r₁, k g) = 1`, and the
condition `r₁ ∣ m₁ − m₂` is detected by characters mod `r₁`. Each such character is induced by a
unique primitive character `χ*` mod a divisor `q' ∣ r₁`. This file proves the exact identities.

* `sum_char_eq_sum_primitive`: `∑_{θ mod k} G(θ) = ∑_{j ∣ k} ∑*_{ψ mod j} G(ψ lifted to k)`. The lift
  is a bijection from primitive characters at divisors of `k` onto all characters mod `k`.
* `sum_primitive_mul_conj`: character detection through primitive characters,
  `∑_{j ∣ r} ∑*_{ψ mod j} 1[(m₁m₂, r) = 1] ψ(m₁) \bar ψ(m₂) = φ(r) 1[(m₂, r) = 1, m₁ ≡ m₂ (r)]`.
* `kPart_mul_kCompl'` and friends: `r = r_k · r'` with `r_k ∣ k^∞` and `(r', k) = 1`, here used
  with `k g` in place of `k`, and with `q'` for the split `r₁ = q' s₁ s₂`.
* `liftChar_apply_eq`: `χ(m) = χ*(m) 1[(m, s₂) = 1]`, where `s₂` is the part of `r₁/q'` coprime
  to `q'`.
* `totient_split`: `φ(q' s₁ s₂) = φ(q') s₁ φ(s₂)`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-! ### Primitive characters at divisors parametrize all characters -/















/-! ### Smooth and coprime parts -/





theorem primeFactors_kPart_subset {q k : ℕ} (hk : k ≠ 0) :
    (kPart q k).primeFactors ⊆ k.primeFactors := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, prime_dvd_of_dvd_kPart hp.1 hp.2.1, hk⟩

/-- `φ(a b) = φ(a) b` when every prime factor of `b` divides `a`. -/
theorem totient_mul_of_primeFactors_subset {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b.primeFactors ⊆ a.primeFactors) : (a * b).totient = a.totient * b := by
  have hpf : (a * b).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul ha hb, union_eq_left.2 h]
  have h1 := Nat.totient_mul_prod_primeFactors (a * b)
  have h2 := Nat.totient_mul_prod_primeFactors a
  rw [hpf] at h1
  have hP : 0 < ∏ p ∈ a.primeFactors, p :=
    prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  refine Nat.eq_of_mul_eq_mul_right hP ?_
  rw [h1, mul_comm a b, mul_assoc, ← h2]
  ring







end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **`φ(q' s₁ s₂) = φ(q') s₁ φ(s₂)`**, where for `t ≠ 0`, `s₁` is the `q'`-smooth part of `t` and
`s₂` its part coprime to `q'`. -/
theorem solution {q' t : ℕ} (hq : q' ≠ 0) (ht : t ≠ 0) :
    (q' * t).totient = q'.totient * kPart t q' * (kCompl t q').totient := by
  have hs1 : kPart t q' ≠ 0 := (kPart_pos t q').ne'
  have hs2 : kCompl t q' ≠ 0 := fun h ↦ ht (by rw [← kPart_mul_kCompl ht q', h, mul_zero])
  conv_lhs => rw [← kPart_mul_kCompl ht q', ← mul_assoc]
  have hcop : Nat.Coprime (q' * kPart t q') (kCompl t q') :=
    Nat.Coprime.mul_left (kCompl_coprime t q').symm (kPart_coprime_kCompl t q')
  rw [Nat.totient_mul hcop, totient_mul_of_primeFactors_subset hq hs1
    (primeFactors_kPart_subset hq)]
