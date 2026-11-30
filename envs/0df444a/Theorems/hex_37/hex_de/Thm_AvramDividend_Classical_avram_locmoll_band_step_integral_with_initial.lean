-- Prove2me | Theorems.hex_37.hex_de.Thm_AvramDividend_Classical_avram_locmoll_band_step_integral_with_initial
-- name    : AvramDividend.Classical.avram_locmoll_band_step_integral_with_initial
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:37:35.963059+00:00
-- url     : https://prove2.me/theorems/37ded6e7-865f-5ef2-b37c-85c5fdffb600
-- title:
--   A supported chronological step function integrates to its initial atom plus weighted positive cells
-- statement:
--   A supported chronological step function integrates to its initial atom plus weighted positive cells
-- source:
--   Exact physical dividend grid ledger b1fb1ecb-b85a-5b16-a96e-a6d7836b45a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_step_integral_with_initial
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (v : ℕ → ℝ) (N : ℕ) (H : ℝ)
    (hv : Monotone v) (h0 : v 0 = 0)
    (hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 H)
    (hc : ∀ t ∈ Ioc 0 H, ∃ i ∈ Finset.range N, t ∈ Ioc (v i) (v (i+1)) ∧
      ∀ j ∈ Finset.range N, t ∈ Ioc (v j) (v (j+1)) → j = i)
    (F : ℝ → ℝ) (f0 : ℝ) (f : ℕ → ℝ)
    (hf0 : F 0 = f0)
    (hf : ∀ i ∈ Finset.range N, ∀ᵐ t ∂μ, t ∈ Ioc (v i) (v (i+1)) → F t = f i) :
    (∫ t, F t ∂μ) = (μ {0}).toReal * f0 +
      ∑ i ∈ Finset.range N, (μ (Ioc (v i) (v (i+1)))).toReal * f i := by sorry
