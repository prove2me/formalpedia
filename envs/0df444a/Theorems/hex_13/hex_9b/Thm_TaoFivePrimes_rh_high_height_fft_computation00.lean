-- Prove2me | Theorems.hex_13.hex_9b.Thm_TaoFivePrimes_rh_high_height_fft_computation00
-- name    : TaoFivePrimes.rh_high_height_fft_computation00
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T02:24:28.631719+00:00
-- url     : https://prove2.me/theorems/139ba999-9511-46cd-baac-ff2d1716ba6a
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation00
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the zeroth normalized gamma moment. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_40.hex_b0.Def_TaoFivePrimes_RHHighFFTInputR00
import Definitions.hex_8f.hex_a5.Def_TaoFivePrimes_RHHighFFTInputI00
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_01.hex_68.Def_TaoFivePrimes_RHHighFFTPositive00
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation00 :
  RHHighPackedFFT.output RHHighFFTInputR00.rows.flatten RHHighFFTInputI00.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive00.rows.flatten := by sorry
