-- Prove2me | solution 1 for Helfgott.norm_G_tail_floor_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T12:38:09.291065+00:00
-- url     : https://prove2.me/submissions/1c548fc3-4bfc-472f-8b5d-70ad302331d6

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Theorems.hex_42.hex_11.Thm_Helfgott_G_tail_uniform_book

open Complex MeasureTheory Set Filter Topology
open scoped Real
open Helfgott

theorem EB_nonneg {T0 : ℝ} (h : 0 ≤ T0) : 0 ≤ EB T0 := by unfold EB; positivity
theorem EA_nonneg (T0 δ : ℝ) : 0 ≤ EA T0 δ := by
  unfold EA; split <;> positivity

theorem norm_G_tail_floor {δ T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {s : ℂ} (hr1 : -1 ≤ s.re)
    (hr2 : s.re ≤ 1) (hτ : T0 < |s.im|) :
    ‖Gr s δ 0‖ ≤ EB T0 * rhoB ^ ⌊(|s.im| - T0) / 4.4⌋₊ +
      EA T0 δ * rhoA δ ^ ⌊(|s.im| - T0) / 4.4⌋₊ := by
  have hT00 : 0 < T0 := by linarith [le_max_right (10 * π * |δ|) 50]
  set k := ⌊(|s.im| - T0) / 4.4⌋₊ with hk
  have hkle : (k : ℝ) * 4.4 ≤ |s.im| - T0 := by
    have h0 : 0 ≤ (|s.im| - T0) / 4.4 := div_nonneg (by linarith) (by norm_num)
    have := Nat.floor_le h0
    rwa [le_div_iff₀ (by norm_num)] at this
  have hGt := G_tail_uniform_book.2 s δ hr1 hr2 hT0 hτ.le
  have hB' : Real.exp (-0.1398 * (|s.im| - T0)) ≤ rhoB ^ k := by
    unfold rhoB; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    nlinarith
  have hA' : EA T0 δ * Real.exp (-1.93 * ((|s.im| - T0) / (π * |δ|))) ≤ EA T0 δ * rhoA δ ^ k := by
    by_cases hδ : δ = 0
    · unfold EA; simp [hδ]
    · refine mul_le_mul_of_nonneg_left ?_ (EA_nonneg T0 δ)
      unfold rhoA; rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have hδ0 : 0 < |δ| := abs_pos.2 hδ
      have hP : 0 < π * |δ| := by positivity
      have h1 : (k : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (|s.im| - T0) / (π * |δ|) := by
        calc (k : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (k : ℝ) * 4.4 / (π * |δ|) := by
              apply div_le_div_of_nonneg_left (by positivity) hP; nlinarith [Real.pi_pos]
          _ ≤ _ := div_le_div_of_nonneg_right hkle hP.le
      have e : (k : ℝ) * -(1.93 * 4.4 / (π * (|δ| + 1))) =
          -1.93 * ((k : ℝ) * 4.4 / (π * (|δ| + 1))) := by ring
      rw [e]; nlinarith
  have := mul_le_mul_of_nonneg_left hB' (EB_nonneg hT00.le)
  linarith

theorem solution :
    ∀ {δ T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {s : ℂ} (hr1 : -1 ≤ s.re)
      (hr2 : s.re ≤ 1) (hτ : T0 < |s.im|),
      ‖Gr s δ 0‖ ≤ EB T0 * rhoB ^ ⌊(|s.im| - T0) / 4.4⌋₊ +
        EA T0 δ * rhoA δ ^ ⌊(|s.im| - T0) / 4.4⌋₊ :=
  norm_G_tail_floor
