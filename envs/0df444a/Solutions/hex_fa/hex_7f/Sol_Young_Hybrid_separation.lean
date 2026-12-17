-- Prove2me | solution 1 for Young.Hybrid.separation
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:07:41.522594+00:00
-- url     : https://prove2.me/submissions/bdfb8750-ba32-4972-a27a-f9a14c398123

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_f6.hex_5b.Thm_Young_Hybrid_contDiff_fSep
import Theorems.hex_23.hex_7e.Thm_Young_Hybrid_exists_bound_fSep
import Theorems.hex_fb.hex_b1.Thm_Young_Hybrid_fSep_eq_zero
import Theorems.hex_36.hex_06.Thm_Young_Hybrid_integral_norm_le_of_support
import Theorems.hex_86.hex_c7.Thm_Young_Hybrid_isBounded_boxSep
import Theorems.hex_3a.hex_4f.Thm_Young_Hybrid_isCompact_boxSep
import Theorems.hex_9c.hex_05.Thm_Young_Hybrid_one_add_norm_pow_mul_norm_fourier_le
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



/-- **Fourier inversion** for smooth compactly supported `f : ℂ → ℂ`. -/
theorem fourier_inversion_of_compact {f : ℂ → ℂ} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) :
    Integrable (𝓕 f) ∧ ∀ z, f z = ∫ w, 𝐞 (inner ℝ w z) • 𝓕 f w := by
  set S : SchwartzMap ℂ ℂ := h₁.toSchwartzMap h₂
  have hS : (S : ℂ → ℂ) = f := rfl
  have hint : Integrable (𝓕 f) := by
    have := (𝓕 S).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe, hS] at this
  refine ⟨hint, fun z ↦ ?_⟩
  have hinv := (h₂.continuous).fourierInv_fourier_eq (h₁.toSchwartzMap h₂).integrable hint
  rw [← Real.fourierInv_eq, hinv]







/-! ### The separated weight

With `R = V/M` and `L = min(R, 1)`, put `x = log(m₂/M)` and `ζ = (log(m₁/m₂) - log(1 + R/16))/L`.
Then `(m₁ - m₂)/V = e^x h(ζ)` with `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, and the weight
`v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}` becomes `fSep(x + iζ)`, a smooth function supported in a
fixed box whose derivatives are `≪ (1 + |s|)^4`, uniformly in `M`, `V` and `T`. -/



























































theorem measurableSet_boxSep : MeasurableSet boxSep :=
  (measurableSet_Icc.preimage Complex.measurable_re).inter
    (measurableSet_Icc.preimage Complex.measurable_im)





theorem volume_boxSep_lt_top : volume boxSep < ⊤ := isBounded_boxSep.measure_lt_top











end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- **Lemma 5.2′ (the analytic content)**: the separated weight `fSep` is smooth, vanishes off
the fixed box `boxSep`, equals the inverse Fourier transform of its Fourier transform, and
`(1 + ‖w‖)^4 |𝓕 fSep(w)| ≤ C (1 + |s|)^4`, uniformly in `R > 0` and `0 ≤ Re s ≤ 2`. -/
theorem solution {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hvs : tsupport v ⊆ Icc (1 / 2) 8)
    (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 →
      Integrable (𝓕 (fSep v ω₀ R s)) ∧
      (∀ z, fSep v ω₀ R s z = ∫ w, 𝐞 (inner ℝ w z) • 𝓕 (fSep v ω₀ R s) w) ∧
      ∀ w, (1 + ‖w‖) ^ 4 * ‖𝓕 (fSep v ω₀ R s) w‖ ≤ C * (1 + ‖s‖) ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fSep hv hvs hω₀ hω
  refine ⟨136 * (5 * (volume.real boxSep * C)), by positivity, fun R hR s hs0 hs2 ↦ ?_⟩
  have hcs : HasCompactSupport (fSep v ω₀ R s) :=
    HasCompactSupport.intro isCompact_boxSep fun z hz ↦ fSep_eq_zero hvs hω hR s hz
  have hcd := contDiff_fSep hv hω₀ hω R s
  obtain ⟨hint, hinv⟩ := fourier_inversion_of_compact hcs hcd
  refine ⟨hint, hinv, fun w ↦ (one_add_norm_pow_mul_norm_fourier_le hcs hcd w).trans ?_⟩
  have hts : tsupport (fSep v ω₀ R s) ⊆ boxSep :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (fSep_eq_zero hvs hω hR s h))
      ((isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im))
  have hj : ∀ j ∈ Finset.range 5, ∫ u, ‖iteratedFDeriv ℝ j (fSep v ω₀ R s) u‖ ≤
      volume.real boxSep * (C * (1 + ‖s‖) ^ 4) := fun j hj5 ↦
    integral_norm_le_of_support measurableSet_boxSep volume_boxSep_lt_top
      (fun z ↦ hC R hR s hs0 hs2 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj5)) z)
      (fun z hz ↦ Function.notMem_support.1 fun h ↦ hz (hts (support_iteratedFDeriv_subset j h)))
  calc 136 * ∑ j ∈ Finset.range 5, ∫ u, ‖iteratedFDeriv ℝ j (fSep v ω₀ R s) u‖
      ≤ 136 * ∑ _j ∈ Finset.range 5, volume.real boxSep * (C * (1 + ‖s‖) ^ 4) := by
        gcongr with j hj5
        exact hj j hj5
    _ = 136 * (5 * (volume.real boxSep * C)) * (1 + ‖s‖) ^ 4 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
