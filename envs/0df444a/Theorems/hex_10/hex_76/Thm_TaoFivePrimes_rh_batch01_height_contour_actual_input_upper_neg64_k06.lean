-- Prove2me | Theorems.hex_10.hex_76.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k06
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k06
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T16:59:23.980995+00:00
-- url     : https://prove2.me/theorems/10766959-bb2f-490f-b4b7-45daad9fa1d1
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k06
-- statement:
--   Exact input identities and integer magnitude bounds for all16384 proposed contour FFT inputs, checked in sequential16-entry blocks. A separate analytic spectrum enclosure and DFT soundness theorem are required for any sign, winding or zero-count claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_fd.hex_f1.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K06
import Definitions.hex_44.hex_90.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K06
import Definitions.hex_ad.hex_e7.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K06

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k06 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K06.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHBatch01ContourInputRUpperNeg64K06.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHBatch01ContourInputIUpperNeg64K06.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K06.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K06.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
