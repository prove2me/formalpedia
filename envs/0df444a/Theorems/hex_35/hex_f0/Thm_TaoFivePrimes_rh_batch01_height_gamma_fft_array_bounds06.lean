-- Prove2me | Theorems.hex_35.hex_f0.Thm_TaoFivePrimes_rh_batch01_height_gamma_fft_array_bounds06
-- name    : TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds06
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T10:32:24.338947+00:00
-- url     : https://prove2.me/theorems/35f0b769-019f-4aea-85cc-da9caf51b6d3
-- title:
--   TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds06
-- statement:
--   Exact shape and magnitude bounds for the two proposed gamma-FFT input matrices at order6:16384 entries,512-entry rows and every biased natural input at most2^167. Checked separately to fit the server verification limit. No analytic, sign, count or RH assertion.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_bc.hex_66.Def_TaoFivePrimes_RHBatch01FFTInputR06
import Definitions.hex_4a.hex_9a.Def_TaoFivePrimes_RHBatch01FFTInputI06

theorem TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds06 :
  ∀ rows∈[RHBatch01FFTInputR06.rows,RHBatch01FFTInputI06.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry
