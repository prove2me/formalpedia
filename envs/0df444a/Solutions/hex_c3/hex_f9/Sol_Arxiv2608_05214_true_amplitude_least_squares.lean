-- Prove2me | solution 1 for Arxiv2608_05214.true_amplitude_least_squares
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:44:52.549178+00:00
-- url     : https://prove2.me/submissions/59a2240d-0091-41a3-8a20-b11380d37956

import Mathlib
import Definitions.hex_30.hex_b7.Def_Arxiv2608_05214_Basic

open MeasureTheory Filter Topology
open scoped ContDiff

theorem solution {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [SigmaFinite μ] (Gp Gm : S → ℝ → ℝ)
    (hGp : MemLp (fun p : S × ℝ => Gp p.1 p.2) 2 (μ.prod volume))
    (hGm : MemLp (fun p : S × ℝ => Gm p.1 p.2) 2 (μ.prod volume))
    (hillum : 0 < ∫ p, Gp p.1 p.2 ^ 2 ∂(μ.prod volume)) :
    (∀ r : ℝ, Arxiv2608_05214.scalarReflectivityMisfit μ Gp Gm
        (Arxiv2608_05214.trueAmplitudeImage μ Gp Gm) ≤
        Arxiv2608_05214.scalarReflectivityMisfit μ Gp Gm r) ∧
    (∀ r : ℝ, Arxiv2608_05214.scalarReflectivityMisfit μ Gp Gm r =
        Arxiv2608_05214.scalarReflectivityMisfit μ Gp Gm
          (Arxiv2608_05214.trueAmplitudeImage μ Gp Gm) →
      r = Arxiv2608_05214.trueAmplitudeImage μ Gp Gm) := by
  set ν := μ.prod (volume : Measure ℝ)
  set f : S × ℝ → ℝ := fun p => Gp p.1 p.2
  set g : S × ℝ → ℝ := fun p => Gm p.1 p.2
  have hff : Integrable (fun p => f p * f p) ν := hGp.integrable_mul hGp
  have hfg : Integrable (fun p => f p * g p) ν := hGp.integrable_mul hGm
  have hgg : Integrable (fun p => g p * g p) ν := hGm.integrable_mul hGm
  set A := ∫ p, g p * g p ∂ν
  set B := ∫ p, f p * g p ∂ν
  set C := ∫ p, f p * f p ∂ν
  have hC : C = ∫ p, f p ^ 2 ∂ν := by simp only [C, sq]
  have hCpos : 0 < C := by rw [hC]; exact hillum
  have hM : ∀ r, Arxiv2608_05214.scalarReflectivityMisfit μ Gp Gm r = A - 2 * r * B + r ^ 2 * C := by
    intro r
    have e : (fun p => (g p - r * f p) ^ 2) =
        fun p => g p * g p - (2 * r) * (f p * g p) + r ^ 2 * (f p * f p) := by
      funext p; ring
    show ∫ p, (g p - r * f p) ^ 2 ∂ν = _
    have i1 : Integrable (fun p => g p * g p - (2 * r) * (f p * g p)) ν := hgg.sub (hfg.const_mul _)
    have i2 : Integrable (fun p => (2 * r) * (f p * g p)) ν := hfg.const_mul _
    have i3 : Integrable (fun p => r ^ 2 * (f p * f p)) ν := hff.const_mul _
    rw [e, integral_add i1 i3, integral_sub hgg i2, integral_const_mul, integral_const_mul]
  have hT : Arxiv2608_05214.trueAmplitudeImage μ Gp Gm = B / C := by
    show (∫ p, f p * g p ∂ν) / ∫ p, f p ^ 2 ∂ν = B / C
    rw [← hC]
  have key : ∀ r, Arxiv2608_05214.scalarReflectivityMisfit μ Gp Gm r -
      Arxiv2608_05214.scalarReflectivityMisfit μ Gp Gm (B / C) = C * (r - B / C) ^ 2 := by
    intro r; rw [hM, hM]; field_simp; ring
  rw [hT]
  refine ⟨fun r => ?_, fun r h => ?_⟩
  · have := key r; nlinarith [sq_nonneg (r - B / C)]
  · have h2 := key r
    rw [h, sub_self] at h2
    have : (r - B / C) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2.symm with h3 | h3
      · exact absurd h3 hCpos.ne'
      · exact h3
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
