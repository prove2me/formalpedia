-- Prove2me | solution 1 for Young.Hybrid.div_totient_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:52.540752+00:00
-- url     : https://prove2.me/submissions/df906d80-7bd6-40ff-b7dc-22bfb33ec39c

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

/-- **`n/φ(n) = ∏_{p ∣ n} p/(p - 1)`.** -/
theorem solution {n : ℕ} (hn : n ≠ 0) :
    (n : ℂ) / (n.totient : ℂ) = ∏ p ∈ n.primeFactors, (p : ℂ) / ((p : ℂ) - 1) := by
  have h := congrArg (fun x : ℕ ↦ (x : ℂ)) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  have hsub : ∏ p ∈ n.primeFactors, (((p - 1 : ℕ)) : ℂ) = ∏ p ∈ n.primeFactors, ((p : ℂ) - 1) :=
    prod_congr rfl fun p hp ↦ by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [hsub] at h
  have ht : (n.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'
  have hp1 : ∏ p ∈ n.primeFactors, ((p : ℂ) - 1) ≠ 0 := prod_ne_zero_iff.2 fun p hp ↦ by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    intro h0
    have : (p : ℂ) = 1 := by linear_combination h0
    norm_cast at this; omega
  rw [prod_div_distrib, div_eq_div_iff ht hp1]
  linear_combination h.symm
