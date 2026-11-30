-- Prove2me | Theorems.hex_37.hex_55.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k07_slice31
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k07_slice31
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T16:35:54.04203+00:00
-- url     : https://prove2.me/theorems/3755caa9-7d55-42ab-a76b-a05f398feab5
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k07_slice31
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the512 nonzero sparse real-spectrum positions beginning at15872. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_a6.hex_04.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K07
import Definitions.hex_63.hex_97.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K07
import Definitions.hex_95.hex_7e.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K07

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k07_slice31 :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K07.rows.flatten RHHighFFTArithmeticBase.chirp (15872+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K07.rows[31]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K07.rows[31]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K07.rows[31]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K07.rows[31]?).getD [])[i]?).getD 0)≤2^167 := by sorry
