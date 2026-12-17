-- Prove2me | solution 1 for Young.Hybrid.near_piece_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:21:00.08247+00:00
-- url     : https://prove2.me/submissions/4080de89-6458-4cd7-9997-63e36b8f772b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_94.hex_8e.Thm_Young_Hybrid_near_summand_eq
import Mathlib

/-!
# The near pieces of `H_∞` in kernel form (blueprint, Prop. 5.5 Step 8)

Fix `d, j, r₀` (with `r₀` `kg`-smooth), the character `x = (c, χ)` and the `m₂`-range
`ω₀(2m₂/2^i)`. The `(u, v)`-summand of `H_∞` is then
`Σ_S ∏_S f_p(s) · κ(c) · 1[orth] A^S_uχ \bar{A'^S_vχ} ŵ_T(L) fSep(ptSep(M, V, m₁, m₂))` with
`M = 2^i/2`, `V = 2^j/2` and the `c`-weight
`κ(c) = 1[(c, kg) = 1, r₀c ≤ 4·2^j/(kQ)] φ(c)⁻¹ (Qk/2) (2/(kr₀cQ))^{s−1} ν_c(s) V^{s−1}`
(`near_summand_eq`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

















end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The near piece, summed over `x` and `(u, v)`, in kernel form.** -/
theorem solution (w : YWeight) {Q T ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) {k g d r₀ : ℕ}
    (hk : k ≠ 0) (hg : g ≠ 0) (hr₀ : 0 < r₀) (hsm : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * g)
    (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j : ℕ) (t : ℝ) :
    ∑ x ∈ allPrim B₀, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
      A u * conj (A v) *
        ((if v.1 * u.2 < u.1 * v.2 then
            wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
          (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
              Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
              ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
            indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀) *
              (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
              (omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) : ℂ) *
              ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
              lineInf (2 * (((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
                (k * g * ((u.1 * v.2) * (v.1 * u.2))) t
          else 0)) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) =
      ∑ S ∈ (primeBox (k * g) N).powerset, (∏ p ∈ S, sepF (ε + t * I) p) *
        ∑ x ∈ allPrim B₀, kappaInf Q ε k g r₀ j t x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond (d * k * r₀) u v then
            twist (sepCoeff A (k * g) S (ε + t * I)) x u *
              conj (twist (sepCoeff' A (k * g) S (ε + t * I)) x v) * wHat w T (logRatio u v) *
              fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) (ε + t * I)
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0) := by
  rw [sum_congr rfl fun x _ ↦ sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦
    near_summand_eq w hQ hε (T := T) (d := d) hk hg hr₀ hsm A hu hv x i j t]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]; enter [2, x]; rw [sum_comm]; enter [2, u]; rw [sum_comm]
