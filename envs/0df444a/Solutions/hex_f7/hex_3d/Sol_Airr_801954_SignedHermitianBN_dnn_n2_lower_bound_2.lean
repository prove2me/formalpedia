-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.dnn_n2_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:14:06.197265+00:00
-- url     : https://prove2.me/submissions/b87ded12-c6a6-4d2f-8ee6-ecbcc04c89f1

import Theorems.hex_6f.hex_8e.Thm_Airr_801954_SignedHermitianBN_dnn_n2_base_case
import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq
import Theorems.hex_65.hex_33.Thm_Airr_801954_SignedHermitianBN_int_sq_nonneg

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (s : Int) :
    1 ≤ 2 * s ^ 2 + 2 * (1 - s) ^ 2 := by
  rw [dnn_n2_base_case, int_pow2_eq]
  have h := int_sq_nonneg (2 * s - 1)
  omega
