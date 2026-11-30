-- Prove2me | Theorems.hex_2f.hex_e9.Thm_TaoFivePrimes_rh_high_height_fft_computation12
-- name    : TaoFivePrimes.rh_high_height_fft_computation12
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:51:31.723036+00:00
-- url     : https://prove2.me/theorems/2fe9b451-8d7f-4218-83a9-37255148fbca
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation12
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order12. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_b2.hex_5d.Def_TaoFivePrimes_RHHighFFTInputR12
import Definitions.hex_71.hex_6b.Def_TaoFivePrimes_RHHighFFTInputI12
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_e6.hex_98.Def_TaoFivePrimes_RHHighFFTPositive12
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation12 :
  RHHighPackedFFT.output RHHighFFTInputR12.rows.flatten RHHighFFTInputI12.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive12.rows.flatten := by sorry
