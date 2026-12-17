-- Prove2me | solution 1 for Young.Hybrid.contDiff_fSep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:45.577822+00:00
-- url     : https://prove2.me/submissions/2ddb9551-3cbb-43a3-b3ee-44f1d7e04d95

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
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





theorem contDiff_hSep (R : ℝ) : ContDiff ℝ ∞ (hSep R) := by
  unfold hSep
  fun_prop

theorem contDiff_gSep (R : ℝ) : ContDiff ℝ ∞ (gSep R) := by
  unfold gSep
  exact (Real.contDiff_exp.comp reCLM.contDiff).mul ((contDiff_hSep R).comp imCLM.contDiff)













theorem contDiff_expSep (s : ℂ) : ContDiff ℝ ∞ (expSep s) := by
  unfold expSep
  exact Complex.contDiff_exp.comp ((contDiff_const.mul ofRealCLM.contDiff))











theorem contDiff_psiSep {ω₀ : ℝ → ℝ} (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2)
    (s : ℂ) : ContDiff ℝ ∞ (psiSep ω₀ s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge 0 y with hy | hy
  · unfold psiSep
    refine (ofRealCLM.contDiff.comp hω₀).contDiffAt.mul ?_
    exact (contDiff_expSep s).contDiffAt.comp y (Real.contDiffAt_log.2 hy.ne')
  · have hev : psiSep ω₀ s =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (show y < 1 / 2 by linarith)] with x hx
      exact psiSep_eq_zero_of_lt hω s fun h ↦ absurd h.1 (not_le.2 hx)
    exact contDiffAt_const.congr_of_eventuallyEq hev















theorem contDiff_vExp {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (vExp v) :=
  ofRealCLM.contDiff.comp (hv.comp Real.contDiff_exp)

theorem fSep_eq (v ω₀ : ℝ → ℝ) (R : ℝ) (s : ℂ) :
    fSep v ω₀ R s = fun z ↦ (vExp v ∘ reCLM) z * (psiSep ω₀ s ∘ gSep R) z := rfl

























end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem solution {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hω₀ : ContDiff ℝ ∞ ω₀)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (R : ℝ) (s : ℂ) : ContDiff ℝ ∞ (fSep v ω₀ R s) := by
  rw [fSep_eq]
  exact ((contDiff_vExp hv).comp reCLM.contDiff).mul
    ((contDiff_psiSep hω₀ hω s).comp (contDiff_gSep R))
