-- Prove2me | solution 1 for Young.Hybrid.contDiff_gfLoc
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:40.227729+00:00
-- url     : https://prove2.me/submissions/7a05b37f-3a7b-46e7-9075-828ded41e28c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_37.hex_17.Thm_Young_Hybrid_hasDerivAt_GammaR_lin
import Mathlib

/-!
# Archimedean separation of variables (Theorem 1.5, stage A2: Young's Lemma 4.3)

For a smooth bump `φ` supported in `[-2, 2]`, `T′ ≥ 1` with `T′ ≤ 2(1 + T′|x|)` on the support
(so `|r| ≍ T′` there, or `T′ = 1`), and `s = σ + iy` with `0 < σ₀ ≤ σ ≤ 1/2`, the function
`f(r) = γ_s(r) φ(r/T′)` is the inverse Fourier transform of `η = 𝓕 f`, and
`∫ |η| ≤ C M_φ (1 + |y|)^5 (T′)^{2σ - 1}` (`archSep`). Here `M_φ` bounds `φ, φ′, φ″`.

Proof: `|η(u)| ≤ ∫|f|` and `(2πu)²|η(u)| ≤ ∫|f″|`, so `(1 + (T′u)²)|η(u)| ≤ ∫|f| + T′²∫|f″|`;
integrate `(1 + (T′u)²)⁻¹`. The derivative bounds come from `gammaFac_deriv_bounds`.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid

/-! ### Smoothness of `r ↦ γ_s(r)` -/

theorem differentiableAt_gammaFacC {s w : ℂ} (h1 : 0 < (s + w * Complex.I).re)
    (h2 : 0 < (s - w * Complex.I).re) (h3 : 0 < (1 - s + w * Complex.I).re)
    (h4 : 0 < (1 - s - w * Complex.I).re) : DifferentiableAt ℂ (gammaFacC s) w := by
  have g : ∀ {c k : ℂ}, 0 < (c + w * k).re →
      DifferentiableAt ℂ (fun w ↦ Complex.Gammaℝ (c + w * k)) w :=
    fun h ↦ (hasDerivAt_GammaR_lin h).differentiableAt
  have e : ∀ c : ℂ, c - w * Complex.I = c + w * -Complex.I := fun c ↦ by ring
  rw [e] at h2 h4
  have e' : gammaFacC s = fun w ↦ Complex.Gammaℝ (s + w * Complex.I) *
      Complex.Gammaℝ (s + w * -Complex.I) / (Complex.Gammaℝ (1 - s + w * Complex.I) *
        Complex.Gammaℝ (1 - s + w * -Complex.I)) := by
    ext w; simp only [gammaFacC, mul_neg, ← sub_eq_add_neg]
  rw [e']
  exact ((g h1).mul (g h2)).div ((g h3).mul (g h4))
    (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h3) (Complex.Gammaℝ_ne_zero_of_re_pos h4))

theorem contDiff_gammaFac {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ gammaFac s r) := by
  set U : Set ℂ := {w | 0 < (s + w * Complex.I).re ∧ 0 < (s - w * Complex.I).re ∧
    0 < (1 - s + w * Complex.I).re ∧ 0 < (1 - s - w * Complex.I).re}
  have hU : IsOpen U := by
    have c : ∀ (c k : ℂ), Continuous fun w : ℂ ↦ (c + w * k).re := fun c k ↦
      Complex.continuous_re.comp (by fun_prop)
    have e : ∀ c : ℂ, (fun w : ℂ ↦ (c - w * Complex.I).re) =
        fun w : ℂ ↦ (c + w * -Complex.I).re := fun c ↦ by ext w; ring_nf
    refine IsOpen.inter (isOpen_lt continuous_const (c s Complex.I))
      (IsOpen.inter (isOpen_lt continuous_const
        (show Continuous fun w : ℂ ↦ (s - w * Complex.I).re by rw [e]; exact c _ _))
        (IsOpen.inter (isOpen_lt continuous_const (c (1 - s) Complex.I))
          (isOpen_lt continuous_const
            (show Continuous fun w : ℂ ↦ (1 - s - w * Complex.I).re by rw [e]; exact c _ _))))
  have hd : DifferentiableOn ℂ (gammaFacC s) U := fun w hw ↦
    (differentiableAt_gammaFacC hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).differentiableWithinAt
  have hc : ContDiffOn ℂ ∞ (gammaFacC s) U := hd.contDiffOn hU
  have hc' : ContDiffOn ℝ ∞ (gammaFacC s) U := hc.restrict_scalars ℝ
  refine hc'.comp_contDiff Complex.ofRealCLM.contDiff fun r ↦ ?_
  show 0 < (s + (r : ℂ) * Complex.I).re ∧ 0 < (s - (r : ℂ) * Complex.I).re ∧
    0 < (1 - s + (r : ℂ) * Complex.I).re ∧ 0 < (1 - s - (r : ℂ) * Complex.I).re
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-! ### `L¹` bound for the Fourier transform from two derivatives -/





/-! ### The localized gamma factor -/

















/-! ### Pointwise bounds -/







/-! ### Lemma 4.3′ -/



end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem solution {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (T' : ℝ) : ContDiff ℝ ∞ (gfLoc s φ T') := by
  unfold gfLoc
  exact (contDiff_gammaFac h0 h1).mul (Complex.ofRealCLM.contDiff.comp
    (hφ.comp (contDiff_id.div_const T')))
