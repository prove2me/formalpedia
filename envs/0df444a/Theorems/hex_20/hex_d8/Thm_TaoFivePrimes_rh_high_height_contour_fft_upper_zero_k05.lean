-- Prove2me | Theorems.hex_20.hex_d8.Thm_TaoFivePrimes_rh_high_height_contour_fft_upper_zero_k05
-- name    : TaoFivePrimes.rh_high_height_contour_fft_upper_zero_k05
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T09:47:58.77891+00:00
-- url     : https://prove2.me/theorems/20d8ac27-1c39-4ce1-831f-80c533047eef
-- title:
--   TaoFivePrimes.rh_high_height_contour_fft_upper_zero_k05
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=0. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_fc.hex_9a.Def_TaoFivePrimes_RHHighContourInputRUpperZeroK05
import Definitions.hex_e1.hex_b1.Def_TaoFivePrimes_RHHighContourInputIUpperZeroK05
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_96.hex_0b.Def_TaoFivePrimes_RHHighContourOutputUpperZeroK05
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_contour_fft_upper_zero_k05 :
  RHHighPackedFFT.output RHHighContourInputRUpperZeroK05.rows.flatten RHHighContourInputIUpperZeroK05.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighContourOutputUpperZeroK05.rows.flatten := by sorry
