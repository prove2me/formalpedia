-- Prove2me | solution 1 for Young.Hybrid.kPart_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:36.800192+00:00
-- url     : https://prove2.me/submissions/b55aa396-3713-42a6-8284-f13a2e56bbc0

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
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ea.hex_73.Thm_Young_Hybrid_coprime_of_primes_dvd
import Theorems.hex_cc.hex_ab.Thm_Young_Hybrid_kCompl_coprime
import Theorems.hex_3f.hex_5f.Thm_Young_Hybrid_kPart_mul_kCompl
import Theorems.hex_bc.hex_0a.Thm_Young_Hybrid_kPart_primes
import Mathlib

/-!
# The moduli sum of `S_{≤Y}` as a `Z_{c,d}` series (blueprint, Prop. 5.3)

Fix `r_k = r` (with every prime of `r` dividing `k`), the primitive conductor `c = q'*` and the
coprimality modulus `g`. The sum over moduli `q = r q'` with `c ∣ q'` and `(q', g) = 1` of
`w(q/Q) · q'/φ(q')` is `(c/φ(c)) Σ_m zCoef_{c, kg}(m) w(m/X)` with `X = Q/(rc)`
(`sum_moduli_eq_tsum`). This is the series that `mellin_shift_zCont` evaluates.

* `kPart_mul_eq`, `kCompl_mul_eq`: `q = a b` with `a` `k`-smooth and `(b, k) = 1` has
  `r_k = a`, `q' = b`.
* `div_totient_eq_prod`: `n/φ(n) = ∏_{p ∣ n} p/(p - 1)`.
* `mul_zCoef_eq`: `(c/φ(c)) zCoef_{c,d}(m) = cm/φ(cm)` when `(m, d) = 1`.
-/

open Finset

namespace Young.Hybrid





















end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- **`r_k(ab) = a`** for `a` `k`-smooth and `(b, k) = 1`. -/
theorem solution {a b k : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ∀ p, p.Prime → p ∣ a → p ∣ k) (hb : Nat.Coprime b k) : kPart (a * b) k = a := by
  have hq : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have e := kPart_mul_kCompl hq k
  apply Nat.dvd_antisymm
  · have h1 : kPart (a * b) k ∣ a * b := ⟨_, e.symm⟩
    exact (coprime_of_primes_dvd (kPart_primes _ k) hb).dvd_of_dvd_mul_right h1
  · have h1 : a ∣ kPart (a * b) k * kCompl (a * b) k := by rw [e]; exact dvd_mul_right a b
    exact (coprime_of_primes_dvd ha (kCompl_coprime _ k)).dvd_of_dvd_mul_right h1
