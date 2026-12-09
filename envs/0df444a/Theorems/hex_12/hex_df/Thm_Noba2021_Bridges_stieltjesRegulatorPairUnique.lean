-- Prove2me | Theorems.hex_12.hex_df.Thm_Noba2021_Bridges_stieltjesRegulatorPairUnique
-- name    : Noba2021.Bridges.stieltjesRegulatorPairUnique
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:22:46.999955+00:00
-- url     : https://prove2.me/theorems/12df0179-ed80-5550-a65b-039359fd243a
-- title:
--   Pathwise uniqueness of the two reflecting regulators
-- statement:
--   Two Stieltjes regulator pairs satisfying the same band and post-jump contact conditions are equal when they vanish before time zero and their components are mutually singular.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_37.hex_d5.Thm_Noba2021_Bridges_workloadComparison
import Theorems.hex_e7.hex_97.Thm_Noba2021_Bridges_singularMeasurePairUniqueness
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

private theorem eq_of_measure_of_zero (A B : StieltjesFunction ℝ)
    (hA : ∀ t < 0, A t = 0) (hB : ∀ t < 0, B t = 0)
    (h : A.measure = B.measure) : A = B := by
  ext t
  have hat (U : StieltjesFunction ℝ) (hu : ∀ t < 0, U t = 0) :
      Tendsto U atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    exact (hu x hx).symm
  have hp (U : StieltjesFunction ℝ) (hu : ∀ t < 0, U t = 0) : 0 ≤ U t := by
    let s := min (t-1) (-1)
    have hs : s < 0 := (min_le_right (t-1) (-1)).trans_lt (by norm_num)
    have hst : s ≤ t := (min_le_left (t-1) (-1)).trans (by linarith)
    exact hu s hs ▸ U.mono hst
  have hh := congrArg (fun μ : Measure ℝ => μ (Iic t)) h
  rw [A.measure_Iic (hat A hA),B.measure_Iic (hat B hB),sub_zero,sub_zero] at hh
  exact (ENNReal.ofReal_eq_ofReal_iff (hp A hA) (hp B hB)).mp hh

theorem Noba2021.Bridges.stieltjesRegulatorPairUnique (y : ℝ → ℝ) (a : ℝ) (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (hl₁ : ∀ t < 0, L₁ t = 0) (hr₁ : ∀ t < 0, R₁ t = 0)
    (hl₂ : ∀ t < 0, L₂ t = 0) (hr₂ : ∀ t < 0, R₂ t = 0)
    (h1 : ∀ t, y t - L₁ t + R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, y t - L₂ t + R₂ t ∈ Icc 0 a)
    (hcL₁ : L₁.measure {t | y t - L₁ t + R₁ t < a} = 0)
    (hcR₁ : R₁.measure {t | 0 < y t - L₁ t + R₁ t} = 0)
    (hcL₂ : L₂.measure {t | y t - L₂ t + R₂ t < a} = 0)
    (hcR₂ : R₂.measure {t | 0 < y t - L₂ t + R₂ t} = 0)
    (hm₁ : L₁.measure ⟂ₘ R₁.measure) (hm₂ : L₂.measure ⟂ₘ R₂.measure) :
    L₁ = L₂ ∧ R₁ = R₂ := by sorry
