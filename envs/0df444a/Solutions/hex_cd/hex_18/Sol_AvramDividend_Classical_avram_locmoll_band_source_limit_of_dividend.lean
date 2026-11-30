-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_source_limit_of_dividend
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:56:13.572944+00:00
-- url     : https://prove2.me/submissions/9af23253-64ac-40df-83d0-80988d7b6292

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (S D : ℕ → ℝ) (T C x H : ℝ)
    (hgrid : ∀ᶠ n in atTop, T + C = x + S n + (D n + C))
    (hD : Tendsto (fun n => D n + C) atTop (𝓝 H)) :
    Tendsto S atTop (𝓝 (T + C - x - H)) := by 
  have h0 : Tendsto (fun _ : ℕ => T + C - x) atTop (𝓝 (T + C - x)) := tendsto_const_nhds
  have h := h0.sub hD
  apply h.congr'
  filter_upwards [hgrid] with n hn
  linarith
