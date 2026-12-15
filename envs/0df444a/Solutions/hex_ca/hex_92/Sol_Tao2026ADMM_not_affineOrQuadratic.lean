-- Prove2me | solution 1 for Tao2026ADMM.not_affineOrQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:06:21.448418+00:00
-- url     : https://prove2.me/submissions/1a00940c-0443-4922-bb0d-a82fe6c06b91

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib
open Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : E → ℝ) (h0 : ∀ᶠ w in 𝓝 0, θ w = 0) (h1 : ∃ w, θ w ≠ 0) :
    ¬ IsAffineOrQuadratic θ := by
  rintro ⟨Q, a, c, hθ⟩
  obtain ⟨w, hw⟩ := h1
  have hT : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
    have := hc'.tendsto 0
    simp only [zero_smul] at this
    exact this
  have hev := hT.eventually h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  have e : ∀ t : ℝ, θ (t • w) = t ^ 2 * ⟪Q w, w⟫ + t * ⟪a, w⟫ + c := by
    intro t
    rw [hθ, map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    ring
  have mem : ∀ t : ℝ, 0 ≤ t → t < ε → θ (t • w) = 0 := by
    intro t ht0 ht
    have : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact ht
    exact hball this
  set s := ε / 3 with hs
  have hs0 : 0 < s := by positivity
  have k0 := mem 0 le_rfl hε
  have k1 := mem s hs0.le (by linarith)
  have k2 := mem (2 * s) (by linarith) (by linarith)
  rw [e] at k0 k1 k2
  set A := ⟪Q w, w⟫
  set B := ⟪a, w⟫
  have hc : c = 0 := by linarith [k0, show (0:ℝ) ^ 2 * A = 0 by ring]
  have hA2 : (2 * s ^ 2) * A = 0 := by nlinarith
  have hA : A = 0 := by
    rcases mul_eq_zero.mp hA2 with h | h
    · exfalso; have : 0 < 2 * s ^ 2 := by positivity
      linarith
    · exact h
  have hB : s * B = 0 := by rw [hA, hc] at k1; linarith
  have hB' : B = 0 := by
    rcases mul_eq_zero.mp hB with h | h
    · linarith
    · exact h
  apply hw
  have := e 1
  rw [one_smul] at this
  rw [this, hA, hB', hc]; ring


