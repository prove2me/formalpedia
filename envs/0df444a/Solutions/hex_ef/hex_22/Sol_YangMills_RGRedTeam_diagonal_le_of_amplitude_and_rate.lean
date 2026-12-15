-- Prove2me | solution 1 for YangMills.RGRedTeam.diagonal_le_of_amplitude_and_rate
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:17:26.195343+00:00
-- url     : https://prove2.me/submissions/13d87e82-c035-4726-bdea-de53eb443551

import Definitions.hex_5a.hex_34.Def_RGTransferCore_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.RGRedTeam

theorem solution {C Δ c l s : ℝ}
    (hC : 0 ≤ C) (hc : c ^ 2 ≤ C) (hl : 0 < l) (hs : 0 < s)
    (hΔ : Δ ≤ physicalRate l s) (n : ℕ) :
    diagonal c l n ≤ C * Real.exp (-Δ * (s * (n : ℝ))) := by
  have hΔs : Δ * s ≤ latticeGap l := by
    rw [physicalRate_eq] at hΔ
    exact (le_div_iff₀ hs).mp hΔ
  have hexponent : -latticeGap l * (n : ℝ) ≤ -Δ * (s * (n : ℝ)) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  rw [diagonal_eq_exp hl]
  calc
    c ^ 2 * Real.exp (-latticeGap l * (n : ℝ)) ≤
        C * Real.exp (-latticeGap l * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ ≤ C * Real.exp (-Δ * (s * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hC
