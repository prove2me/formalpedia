-- Prove2me | solution 1 for Erdos910.Rudin.Chains.IsPiece.exists_hor_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:56.144138+00:00
-- url     : https://prove2.me/submissions/576f8fc0-47ae-4a70-95d6-aafc4f64febd

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}
theorem solution {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (a : ℝ) b) : ∃ x ∈ Ioo (pc.c : ℝ) pc.e, pc.hor x = x₀ := by
  have hP := h.P_pos
  have := h.ends
  simp only [Piece.hor_eq] at this ⊢
  rcases this with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩ <;> rw [hs] at ha hb ⊢
  · refine ⟨(x₀ - pc.α) * pc.P, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.1]
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.2]
  · refine ⟨(pc.α - x₀) * pc.P, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.2]
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.1]
