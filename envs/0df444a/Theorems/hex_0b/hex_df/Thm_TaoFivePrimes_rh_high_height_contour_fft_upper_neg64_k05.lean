-- Prove2me | Theorems.hex_0b.hex_df.Thm_TaoFivePrimes_rh_high_height_contour_fft_upper_neg64_k05
-- name    : TaoFivePrimes.rh_high_height_contour_fft_upper_neg64_k05
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T06:14:41.873161+00:00
-- url     : https://prove2.me/theorems/0bdfd93e-870d-4e20-baba-5fcf19a7b388
-- title:
--   TaoFivePrimes.rh_high_height_contour_fft_upper_neg64_k05
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=-64. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_3b.hex_99.Def_TaoFivePrimes_RHHighContourInputRUpperNeg64K05
import Definitions.hex_eb.hex_22.Def_TaoFivePrimes_RHHighContourInputIUpperNeg64K05
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_75.hex_70.Def_TaoFivePrimes_RHHighContourOutputUpperNeg64K05
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_contour_fft_upper_neg64_k05 :
  RHHighPackedFFT.output RHHighContourInputRUpperNeg64K05.rows.flatten RHHighContourInputIUpperNeg64K05.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighContourOutputUpperNeg64K05.rows.flatten := by sorry
