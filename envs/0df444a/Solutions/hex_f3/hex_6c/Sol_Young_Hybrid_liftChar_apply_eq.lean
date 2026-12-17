-- Prove2me | solution 1 for Young.Hybrid.liftChar_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:41.270969+00:00
-- url     : https://prove2.me/submissions/eafe4840-31e4-4bf9-af4d-2990382bc72e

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
import Theorems.hex_77.hex_c7.Thm_Young_Hybrid_char_natCast_eq_zero
import Theorems.hex_3f.hex_5f.Thm_Young_Hybrid_kPart_mul_kCompl
import Theorems.hex_6a.hex_4a.Thm_Young_Hybrid_liftChar_apply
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











/-- `(m, q' t) = 1` iff `(m, q') = 1` and `(m, s₂) = 1`: the primes of `s₁` divide `q'`. -/
theorem coprime_mul_iff_kCompl {m q' t : ℕ} (_hq : q' ≠ 0) (ht : t ≠ 0) :
    Nat.Coprime m (q' * t) ↔ Nat.Coprime m q' ∧ Nat.Coprime m (kCompl t q') := by
  conv_lhs => rw [← kPart_mul_kCompl ht q', ← mul_assoc]
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    refine Nat.coprime_of_dvd fun p hp hm hs ↦ ?_
    have := prime_dvd_of_dvd_kPart hp hs
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hm h1) this)



end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **`χ(m) = χ*(m) 1[(m, s₂) = 1]`**: the lift to level `q' t` of a character `ψ` mod `q'`
agrees with `ψ` except at the `m` sharing a prime with `s₂`, the part of `t` coprime to `q'`. -/
theorem solution {q' t : ℕ} (hq : q' ≠ 0) (ht : t ≠ 0) (ψ : DirichletCharacter ℂ q')
    (m : ℕ) :
    liftChar (q' * t) ⟨q', ψ⟩ m = ψ m * (if Nat.Coprime m (kCompl t q') then 1 else 0) := by
  rw [liftChar_apply (k := q' * t) (x := ⟨q', ψ⟩) (Dvd.intro t rfl)]
  simp only [coprime_mul_iff_kCompl hq ht]
  by_cases h1 : Nat.Coprime m q'
  · by_cases h2 : Nat.Coprime m (kCompl t q')
    · rw [if_pos ⟨h1, h2⟩, if_pos h2, mul_one]
    · rw [if_neg fun h ↦ h2 h.2, if_neg h2, mul_zero]
  · have : ψ m = 0 := char_natCast_eq_zero ψ (fun h ↦ h1 h)
    rw [if_neg fun h ↦ h1 h.1, this, zero_mul]
