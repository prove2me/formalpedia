-- Prove2me | Theorems.hex_23.hex_72.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k06_slice01
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k06_slice01
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T10:07:01.583807+00:00
-- url     : https://prove2.me/theorems/2372af0c-d644-4976-9e1f-68a295cda3bb
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k06_slice01
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at512. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_fd.hex_f1.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K06
import Definitions.hex_44.hex_90.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K06
import Definitions.hex_ad.hex_e7.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K06

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k06_slice01 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K06.rows.flatten RHHighFFTArithmeticBase.chirp (512+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K06.rows[1]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K06.rows[1]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K06.rows[1]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K06.rows[1]?).getD [])[i]?).getD 0)≤2^167 := by sorry
