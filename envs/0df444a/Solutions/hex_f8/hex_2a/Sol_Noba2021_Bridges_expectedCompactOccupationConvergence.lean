-- Prove2me | solution 1 for Noba2021.Bridges.expectedCompactOccupationConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:28:12.371245+00:00
-- url     : https://prove2.me/submissions/14122666-6442-46c7-a133-2893119e78ec

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T C : ℝ) (hC : 0≤C)
    (G : ℕ → Ω → ℝ → ℝ) (g : Ω → ℝ → ℝ)
    (hm : ∀ᵐ ω ∂P, ∀ n, AEStronglyMeasurable (G n ω) (volume.restrict (Ioc 0 T)))
    (hb : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ s ∂volume.restrict (Ioc 0 T), ‖G n ω s‖≤C)
    (hlim : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Tendsto (fun n => G n ω s) atTop (𝓝 (g ω s)))
    (hP : ∀ n, AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) T,G n ω s ∂(volume : Measure ℝ)) P) :
    Tendsto (fun n => ∫ ω, ∫ s in Ioc (0:ℝ) T,G n ω s ∂(volume : Measure ℝ) ∂P) atTop
      (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) T,g ω s ∂(volume : Measure ℝ) ∂P)) := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hConv : ∀ᵐ ω ∂P, Tendsto (fun n => ∫ s, G n ω s ∂μ) atTop
      (𝓝 (∫ s,g ω s ∂μ)) := by
    filter_upwards [hm,hb,hlim] with ω ho hB hL
    exact tendsto_integral_of_dominated_convergence (fun _ => C) ho (integrable_const C) hB hL
  have hBound (n : ℕ) : ∀ᵐ ω ∂P, ‖∫ s,G n ω s ∂μ‖≤C*(μ Set.univ).toReal := by
    filter_upwards [hb] with ω ho
    have H := norm_integral_le_of_norm_le (integrable_const (μ:=μ) C) (ho n)
    rwa [integral_const,smul_eq_mul,measureReal_def,mul_comm] at H
  exact tendsto_integral_of_dominated_convergence (fun _ => C*(μ Set.univ).toReal)
    hP (integrable_const _) hBound hConv
