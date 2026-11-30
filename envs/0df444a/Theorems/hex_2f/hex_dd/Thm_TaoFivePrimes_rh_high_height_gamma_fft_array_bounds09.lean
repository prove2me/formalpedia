-- Prove2me | Theorems.hex_2f.hex_dd.Thm_TaoFivePrimes_rh_high_height_gamma_fft_array_bounds09
-- name    : TaoFivePrimes.rh_high_height_gamma_fft_array_bounds09
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:12:00.287889+00:00
-- url     : https://prove2.me/theorems/2fdd675c-d891-4327-b884-d418e73e3e7e
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fft_array_bounds09
-- statement:
--   Exact shape and magnitude bounds for the two proposed gamma-FFT input matrices at order9:16384 entries,512-entry rows and every biased natural input at most2^167. Checked separately to fit the server verification limit. No analytic, sign, count or RH assertion.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_10.hex_66.Def_TaoFivePrimes_RHHighFFTInputR09
import Definitions.hex_a5.hex_c7.Def_TaoFivePrimes_RHHighFFTInputI09

theorem TaoFivePrimes.rh_high_height_gamma_fft_array_bounds09 :
  ∀ rows∈[RHHighFFTInputR09.rows,RHHighFFTInputI09.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry
