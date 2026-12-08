-- Prove2me | solution 1 for Helfgott.etaStar_gap_point2_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T13:31:40.090459+00:00
-- url     : https://prove2.me/submissions/4df7cdcc-fb4b-4310-8579-bdaf2379680f

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Mathlib.Tactic
open MeasureTheory
open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (α : AddCircle (1 : ℝ))
    (h1 : α ∈ majorArcs 8 150000 (x / 49))
    (h2 : α ∉ majorArcs 8 150000 x) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ 300000 ∧ IsCoprime a (q : ℤ) ∧
      (600000 : ℝ) / (49 * (q : ℝ)) ≤
        dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) ∧
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  have hxne : (x : ℝ) ≠ 0 := ne_of_gt hx0
  have hy : (0 : ℝ) < x / 49 := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  have hyne : (x / 49 : ℝ) ≠ 0 := ne_of_gt hy
  simp only [majorArcs, Set.mem_setOf_eq] at h1 h2
  obtain ⟨q, a, hq0, haq, hcop, hodd | heven⟩ := h1
  · -- odd case: q odd, q ≤ 150000, dist < 8·150000/(2·q·(x/49))
    obtain ⟨hqo, hqr, hdist⟩ := hodd
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    -- exclusion from the arcs at scale x (odd case)
    have hout : ¬ (dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) <
        8 * 150000 / (2 * (q : ℝ) * x)) := by
      intro hd
      exact h2 ⟨q, a, hq0, haq, hcop, Or.inl ⟨hqo, hqr, hd⟩⟩
    have hge : 8 * 150000 / (2 * (q : ℝ) * x) ≤
        dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) := le_of_not_gt hout
    refine ⟨q, (a : ℤ), hq0, ?_, ?_, ?_, ?_⟩
    · have hqle : (q : ℝ) ≤ 150000 := by exact_mod_cast hqr
      linarith
    · rw [Int.isCoprime_iff_nat_coprime]
      simpa using hcop
    · have hcast : (((a : ℤ) : ℝ)) = (a : ℝ) := by push_cast; ring
      rw [hcast]
      have hstep : 8 * 150000 / (2 * (q : ℝ) * x) * (x / 49) ≤
          dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49) :=
        mul_le_mul_of_nonneg_right hge hy.le
      have hEq : 8 * 150000 / (2 * (q : ℝ) * x) * (x / 49) = 600000 / (49 * (q : ℝ)) := by
        field_simp [hxne, hqne]
        ring
      calc (600000 : ℝ) / (49 * (q : ℝ))
          = 8 * 150000 / (2 * (q : ℝ) * x) * (x / 49) := hEq.symm
        _ ≤ dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49) := hstep
    · have hcast : (((a : ℤ) : ℝ)) = (a : ℝ) := by push_cast; ring
      rw [hcast]
      have hstep : dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49) <
          (8 * 150000 / (2 * (q : ℝ) * (x / 49))) * (x / 49) :=
        mul_lt_mul_of_pos_right hdist hy
      have hEq : (8 * 150000 / (2 * (q : ℝ) * (x / 49))) * (x / 49) =
          4 * 150000 / (q : ℝ) := by
        field_simp [hyne, hqne]
        ring
      have hlt : (4 * 150000 / (q : ℝ)) < 8 * 150000 / (q : ℝ) := by
        have hq1 : (0 : ℝ) < 150000 / (q : ℝ) := by positivity
        have := mul_lt_mul_of_pos_right (by norm_num : (4 : ℝ) < 8) hq1
        field_simp at this ⊢
        linarith
      calc dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49)
          < (8 * 150000 / (2 * (q : ℝ) * (x / 49))) * (x / 49) := hstep
        _ = 4 * 150000 / (q : ℝ) := hEq
        _ < 8 * 150000 / (q : ℝ) := hlt
  · -- even case: q even, q ≤ 300000, dist < 8·150000/(q·(x/49))
    obtain ⟨hqe, hqr, hdist⟩ := heven
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    -- exclusion from the arcs at scale x (even case)
    have hout : ¬ (dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) <
        8 * 150000 / ((q : ℝ) * x)) := by
      intro hd
      exact h2 ⟨q, a, hq0, haq, hcop, Or.inr ⟨hqe, hqr, hd⟩⟩
    have hge : 8 * 150000 / ((q : ℝ) * x) ≤
        dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) := le_of_not_gt hout
    refine ⟨q, (a : ℤ), hq0, ?_, ?_, ?_, ?_⟩
    · have hqle : (q : ℝ) ≤ 2 * 150000 := by exact_mod_cast hqr
      linarith
    · rw [Int.isCoprime_iff_nat_coprime]
      simpa using hcop
    · have hcast : (((a : ℤ) : ℝ)) = (a : ℝ) := by push_cast; ring
      rw [hcast]
      have hstep : 8 * 150000 / ((q : ℝ) * x) * (x / 49) ≤
          dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49) :=
        mul_le_mul_of_nonneg_right hge hy.le
      have hEq : 8 * 150000 / ((q : ℝ) * x) * (x / 49) = 8 * 150000 / (49 * (q : ℝ)) := by
        field_simp [hxne, hqne]
      have hle : 600000 / (49 * (q : ℝ)) ≤ 8 * 150000 / (49 * (q : ℝ)) := by
        have h0 : (0 : ℝ) < 49 * (q : ℝ) := by nlinarith
        rw [div_le_div_iff₀ h0 h0]
        linarith
      calc (600000 : ℝ) / (49 * (q : ℝ))
          ≤ 8 * 150000 / (49 * (q : ℝ)) := hle
        _ = 8 * 150000 / ((q : ℝ) * x) * (x / 49) := hEq.symm
        _ ≤ dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49) := hstep
    · have hcast : (((a : ℤ) : ℝ)) = (a : ℝ) := by push_cast; ring
      rw [hcast]
      have hstep : dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49) <
          (8 * 150000 / ((q : ℝ) * (x / 49))) * (x / 49) :=
        mul_lt_mul_of_pos_right hdist hy
      have hEq : (8 * 150000 / ((q : ℝ) * (x / 49))) * (x / 49) = 8 * 150000 / (q : ℝ) := by
        field_simp [hyne, hqne]
      calc dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49)
          < (8 * 150000 / ((q : ℝ) * (x / 49))) * (x / 49) := hstep
        _ = 8 * 150000 / (q : ℝ) := hEq
