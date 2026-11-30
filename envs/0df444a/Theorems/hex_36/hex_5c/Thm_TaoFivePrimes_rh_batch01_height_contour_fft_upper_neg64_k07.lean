-- Prove2me | Theorems.hex_36.hex_5c.Thm_TaoFivePrimes_rh_batch01_height_contour_fft_upper_neg64_k07
-- name    : TaoFivePrimes.rh_batch01_height_contour_fft_upper_neg64_k07
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T10:41:41.086869+00:00
-- url     : https://prove2.me/theorems/365c5b85-dfe2-40c6-bf25-0e47f944ede9
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_fft_upper_neg64_k07
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=-64. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_a6.hex_04.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K07
import Definitions.hex_63.hex_97.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K07
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_d2.hex_2b.Def_TaoFivePrimes_RHBatch01ContourOutputUpperNeg64K07
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_contour_fft_upper_neg64_k07 :
  RHHighPackedFFT.output RHBatch01ContourInputRUpperNeg64K07.rows.flatten RHBatch01ContourInputIUpperNeg64K07.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01ContourOutputUpperNeg64K07.rows.flatten := by sorry
