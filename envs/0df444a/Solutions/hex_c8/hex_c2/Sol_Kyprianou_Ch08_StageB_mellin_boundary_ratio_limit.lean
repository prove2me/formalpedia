-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.mellin_boundary_ratio_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:29:00.309502+00:00
-- url     : https://prove2.me/submissions/59b0003f-35d0-42c8-9933-c9d763a0dd57

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Theorems.hex_78.hex_ec.Thm_Kyprianou_Ch08_StageB_mellin_boundary_normalized_limit

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem solution (G₁ G₂ : ℝ → ℝ) (hm₁ : Measurable G₁) (hm₂ : Measurable G₂)
    (hn₁ : ∀ u : ℝ, 0 < u → 0 ≤ G₁ u) (hn₂ : ∀ u : ℝ, 0 < u → 0 ≤ G₂ u)
    (h₁ : Tendsto G₁ (𝓝[>] (0 : ℝ)) (𝓝 1))
    (h₂ : Tendsto G₂ (𝓝[>] (0 : ℝ)) (𝓝 1))
    (ν₁ ν₂ : ℝ) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hI₁ : IntegrableOn (fun u : ℝ => G₁ u * u ^ (ν₁ - 1)) (Ioi 0))
    (hI₂ : IntegrableOn (fun u : ℝ => G₂ u * u ^ (ν₂ - 1)) (Ioi 0)) :
    (∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun u : ℝ => G₁ u * u ^ (ν - 1)) (Ioi 0) ∧
      IntegrableOn (fun u : ℝ => G₂ u * u ^ (ν - 1)) (Ioi 0) ∧
      0 < ∫ u in Ioi (0 : ℝ), G₂ u * u ^ (ν - 1)) ∧
    Tendsto (fun ν : ℝ =>
      (∫ u in Ioi (0 : ℝ), G₁ u * u ^ (ν - 1)) /
      (∫ u in Ioi (0 : ℝ), G₂ u * u ^ (ν - 1))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  obtain ⟨hIntegr₁,hLim₁⟩ := Kyprianou.Ch08.StageB.mellin_boundary_normalized_limit G₁ hm₁ hn₁ h₁ ν₁ hν₁ hI₁
  obtain ⟨hIntegr₂,hLim₂⟩ := Kyprianou.Ch08.StageB.mellin_boundary_normalized_limit G₂ hm₂ hn₂ h₂ ν₂ hν₂ hI₂
  have hνp : ∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ), 0 < ν := self_mem_nhdsWithin
  refine ⟨?_,?_⟩
  · filter_upwards [hIntegr₁,hIntegr₂,hνp,(tendsto_order.1 hLim₂).1 0 zero_lt_one]
      with ν hIν₁ hIν₂ hν hPos
    exact ⟨hIν₁,hIν₂,pos_of_mul_pos_right hPos hν.le⟩
  · have hh := hLim₁.div hLim₂ one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [hνp] with ν hν
    exact mul_div_mul_left _ _ hν.ne'
