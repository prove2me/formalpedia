-- Prove2me | Theorems.hex_43.hex_70.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k03_slice30
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k03_slice30
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T15:53:00.973152+00:00
-- url     : https://prove2.me/theorems/43706752-aef9-4444-ac3f-f01d4c64661a
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k03_slice30
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at15360. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_1a.hex_34.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K03
import Definitions.hex_01.hex_cc.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K03
import Definitions.hex_5e.hex_ef.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K03

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k03_slice30 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K03.rows.flatten RHHighFFTArithmeticBase.chirp (15360+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K03.rows[30]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K03.rows[30]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K03.rows[30]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K03.rows[30]?).getD [])[i]?).getD 0)≤2^167 := by sorry
