-- Prove2me | Theorems.hex_37.hex_e3.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k04
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T16:49:41.284545+00:00
-- url     : https://prove2.me/theorems/37e35e0f-018d-4c65-9afc-71f8debf7c47
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k04
-- statement:
--   Exact input identities and integer magnitude bounds for all16384 proposed contour FFT inputs, checked in sequential16-entry blocks. A separate analytic spectrum enclosure and DFT soundness theorem are required for any sign, winding or zero-count claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_d0.hex_c8.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K04
import Definitions.hex_f8.hex_1e.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K04
import Definitions.hex_77.hex_cb.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K04

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k04 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K04.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHBatch01ContourInputRUpperNeg64K04.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHBatch01ContourInputIUpperNeg64K04.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K04.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K04.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
