-- Prove2me | Theorems.hex_02.hex_56.Thm_TaoFivePrimes_rh_high_height_fft_computation13
-- name    : TaoFivePrimes.rh_high_height_fft_computation13
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T04:08:30.533979+00:00
-- url     : https://prove2.me/theorems/0256c045-6acd-4e86-876f-0caaf7ac4c0d
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation13
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order13. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_3c.hex_57.Def_TaoFivePrimes_RHHighFFTInputR13
import Definitions.hex_c8.hex_2f.Def_TaoFivePrimes_RHHighFFTInputI13
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_c8.hex_6b.Def_TaoFivePrimes_RHHighFFTPositive13
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation13 :
  RHHighPackedFFT.output RHHighFFTInputR13.rows.flatten RHHighFFTInputI13.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive13.rows.flatten := by sorry
