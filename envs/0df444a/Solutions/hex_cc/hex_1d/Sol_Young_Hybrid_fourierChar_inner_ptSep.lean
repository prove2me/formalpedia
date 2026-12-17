-- Prove2me | solution 1 for Young.Hybrid.fourierChar_inner_ptSep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:54:53.616107+00:00
-- url     : https://prove2.me/submissions/a6209879-4489-4161-9674-3b915e675eb0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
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
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_90.hex_63.Thm_Young_Hybrid_inner_complex_real
import Mathlib

/-!
# Separation of the joint weight (blueprint, Lemma 5.2′ applied, Prop. 5.5 Step 8)

In the shifted part of `O₊`, the pair `(u, v)` is coupled, apart from characters and `ŵ`, only
through `ω₀(D/V) D^{s−1}`, `D = m₁ − m₂`. With a second dyadic weight `ω₀(m₂/M)` this is
`V^{s−1} f_s(z)` at the point `z = ptSep(M, V, m₁, m₂)`, where `f_s = fSep ω₀ ω₀ (V/M) s`
(`kernel_eq_fSep`). By Fourier inversion `f_s(z) = ∫ e(⟨w, z⟩) f̂_s(w) dw`, and the phase
`e(⟨w, z⟩)` splits as `c(w) · φ_w(u) · \bar{φ'_w(v)}` with unimodular `φ_w, φ'_w` when
`m₁ = u₁v₂`, `m₂ = v₁u₂` (`fourierChar_inner_ptSep`). So for each `w` the `(u, v)`-sum is a bilinear
form in the twisted coefficients `A_u φ_w(u)` and `A_v φ'_w(v)`, which have the same norms.
-/

open Finset Complex Real MeasureTheory
open scoped FourierTransform

namespace Young.Hybrid





theorem fourierChar_eq_phase (θ : ℝ) : ((𝐞 θ : Circle) : ℂ) = phase θ := by
  rw [Real.fourierChar_apply, phase]
  push_cast
  ring_nf

theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem phase_neg (a : ℝ) : phase (-a) = (starRingEnd ℂ) (phase a) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring





end Young.Hybrid



open Finset Complex Real MeasureTheory
open scoped FourierTransform
open Young
open Young.Hybrid

/-- **The phase splits.** With `a = Re w`, `b = Im w / L`, `L = min(V/M, 1)`,
`c₀ = log(1 + V/(16M))`, and `m₁ = u₁v₂`, `m₂ = v₁u₂` (all `≥ 1`):
`e(⟨w, ptSep⟩) = e(−a log M − b c₀) · e(b log u₁ + (a−b) log u₂) · \bar{e(−(a−b) log v₁ − b log v₂)}`. -/
theorem solution {M V : ℝ} (hM : 0 < M) (w : ℂ) {u v : ℕ × ℕ}
    (hu1 : 0 < u.1) (hu2 : 0 < u.2) (hv1 : 0 < v.1) (hv2 : 0 < v.2) :
    ((𝐞 (inner ℝ w (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))) : Circle) : ℂ) =
      phase (-(w.re * Real.log M) - w.im / min (V / M) 1 * Real.log (1 + V / M / 16)) *
        (phase (w.im / min (V / M) 1 * Real.log u.1 +
            (w.re - w.im / min (V / M) 1) * Real.log u.2) *
          (starRingEnd ℂ) (phase (-((w.re - w.im / min (V / M) 1) * Real.log v.1) -
            w.im / min (V / M) 1 * Real.log v.2))) := by
  rw [fourierChar_eq_phase, inner_complex_real, ← phase_neg, ← phase_add, ← phase_add]
  congr 1
  have a1 : (0 : ℝ) < u.1 := by exact_mod_cast hu1
  have a2 : (0 : ℝ) < u.2 := by exact_mod_cast hu2
  have b1 : (0 : ℝ) < v.1 := by exact_mod_cast hv1
  have b2 : (0 : ℝ) < v.2 := by exact_mod_cast hv2
  have hre : (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)).re =
      Real.log ((v.1 * u.2 : ℕ) / M) := rfl
  have him : (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)).im =
      (Real.log ((u.1 * v.2 : ℕ) / (v.1 * u.2 : ℕ)) - Real.log (1 + V / M / 16)) /
        min (V / M) 1 := rfl
  rw [hre, him]
  push_cast
  rw [Real.log_div (by positivity) hM.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul a1.ne' b2.ne', Real.log_mul b1.ne' a2.ne']
  ring
