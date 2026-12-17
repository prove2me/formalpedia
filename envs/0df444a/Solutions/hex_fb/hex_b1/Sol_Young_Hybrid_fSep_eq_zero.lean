-- Prove2me | solution 1 for Young.Hybrid.fSep_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:46.766458+00:00
-- url     : https://prove2.me/submissions/5b29f6d3-11bc-4cb4-86d3-e8e143de5594

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_7f.hex_ea.Thm_Young_Hybrid_one_add_four_mul_le
import Theorems.hex_31.hex_50.Thm_Young_Hybrid_psiSep_eq_zero_of_lt
import Mathlib

/-!
# Separation of variables (blueprint, Lemma 5.2′, stage 5): the Fourier tools

A weight `F(m₁, m₂)` that couples `m₁` and `m₂` is separated by Fourier inversion in the log
variables. We work on `ℂ ≅ ℝ²` as a real inner product space, with `⟪w, z⟫ = w.re z.re + w.im z.im`.

* `fourier_inversion_of_compact`: a smooth compactly supported `f : ℂ → ℂ` satisfies
  `f z = ∫ e(⟪w, z⟫) 𝓕f(w) dw`, with `𝓕f` integrable.
* `one_add_norm_pow_mul_norm_fourier_le`: `(1 + ‖w‖)^4 ‖𝓕f(w)‖ ≤ 136 ∑_{j ≤ 4} ∫ ‖D^j f‖`.
* `integral_norm_le_of_support`: if `‖g‖ ≤ B` and `g` vanishes off a set `S` of finite measure,
  then `∫ ‖g‖ ≤ vol(S) B`.

The weight of the blueprint, `v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}`, is `fSep` at the point
`ptSep M V m₁ m₂ = log(m₂/M) + iζ`, `ζ = (log(m₁/m₂) - log(1 + R/16))/min(R, 1)`, `R = V/M`
(`fSep_ptSep`). In these coordinates the weight is supported in a fixed box and all its
derivatives up to order 4 are `≪ (1 + |s|)^4`, uniformly in `M`, `V` (`exists_bound_fSep`). So:

* `separation`: `fSep = 𝓕⁻(𝓕 fSep)`, `𝓕 fSep` is integrable, and
  `(1 + ‖w‖)^4 |𝓕 fSep(w)| ≤ C (1 + |s|)^4` for `0 ≤ Re s ≤ 2`.

Since `e(⟪w, ptSep⟫) = (m₂/M)^{2πi w.re} ((m₁/m₂)/(1 + R/16))^{2πi w.im / L}`, this writes the
weight as `∫ H(w) m₂^{iu} (m₁/m₂)^{iτ} dw` with `u = 2π w.re`, `τ = 2π w.im/L` and
`|H| = |𝓕 fSep|`. This is the blueprint's Lemma 5.2′, with `U = 1/L` for the τ-scale; the
`ŵ(T log(m₁/m₂))` factor is kept as the original `t`-integral instead of being folded into the
weight.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid











/-! ### The separated weight

With `R = V/M` and `L = min(R, 1)`, put `x = log(m₂/M)` and `ζ = (log(m₁/m₂) - log(1 + R/16))/L`.
Then `(m₁ - m₂)/V = e^x h(ζ)` with `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, and the weight
`v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}` becomes `fSep(x + iζ)`, a smooth function supported in a
fixed box whose derivatives are `≪ (1 + |s|)^4`, uniformly in `M`, `V` and `T`. -/













































theorem vExp_eq_zero {v : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8) {x : ℝ}
    (hx : x ∉ Icc (Real.log (1 / 2)) (Real.log 8)) : vExp v x = 0 := by
  unfold vExp
  rw [image_eq_zero_of_notMem_tsupport (f := v), Complex.ofReal_zero]
  intro h
  have h' := hv h
  apply hx
  constructor
  · rw [← Real.log_exp x]; exact Real.log_le_log (by norm_num) h'.1
  · rw [← Real.log_exp x]; exact Real.log_le_log (Real.exp_pos x) h'.2































end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem solution {v ω₀ : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) {R : ℝ} (hR : 0 < R) (s : ℂ) {z : ℂ} (hz : z ∉ boxSep) :
    fSep v ω₀ R s z = 0 := by
  unfold fSep
  by_cases hx : z.re ∈ Icc (Real.log (1 / 2)) (Real.log 8)
  swap
  · have := vExp_eq_zero hv hx
    unfold vExp at this
    rw [this, zero_mul]
  by_cases hg : gSep R z ∈ Icc (1 / 2 : ℝ) 2
  swap
  · rw [psiSep_eq_zero_of_lt hω s hg, mul_zero]
  exfalso
  apply hz
  refine ⟨hx, ?_⟩
  have hex : Real.exp z.re ∈ Icc (1 / 2 : ℝ) 8 := by
    constructor
    · rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)]; exact Real.exp_le_exp.2 hx.1
    · rw [← Real.exp_log (show (0 : ℝ) < 8 by norm_num)]; exact Real.exp_le_exp.2 hx.2
  have hpos := Real.exp_pos z.re
  have hh1 : 1 / 16 ≤ hSep R z.im := by
    have := hg.1
    unfold gSep at this
    by_contra hc
    push Not at hc
    have : Real.exp z.re * hSep R z.im < 8 * (1 / 16) := by
      rcases le_or_gt (hSep R z.im) 0 with h0 | h0
      · nlinarith
      · exact mul_lt_mul' hex.2 hc h0.le (by norm_num)
    linarith
  have hh4 : hSep R z.im ≤ 4 := by
    have := hg.2
    unfold gSep at this
    by_contra hc
    push Not at hc
    have : 1 / 2 * 4 < Real.exp z.re * hSep R z.im :=
      mul_lt_mul' hex.1 hc (by norm_num) hpos
    linarith
  have hL0 : 0 < min R 1 := lt_min hR one_pos
  unfold hSep at hh1 hh4
  rw [le_div_iff₀ hR] at hh1
  rw [div_le_iff₀ hR] at hh4
  constructor
  · by_contra hc
    push Not at hc
    have : Real.exp (min R 1 * z.im) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    nlinarith
  · by_contra hc
    push Not at hc
    have h5 := one_add_four_mul_le hR
    have : Real.exp (5 * min R 1) < Real.exp (min R 1 * z.im) :=
      Real.exp_lt_exp.2 (by nlinarith)
    have hR16 : 0 < 1 + R / 16 := by positivity
    nlinarith
