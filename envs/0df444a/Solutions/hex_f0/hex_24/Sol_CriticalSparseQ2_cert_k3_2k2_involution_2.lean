-- Prove2me | solution 2 for CriticalSparseQ2.cert_k3_2k2_involution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:09:00.315017+00:00
-- url     : https://prove2.me/submissions/79ca3659-3443-4624-9868-8dc060dd2184

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_4d.hex_9a.Thm_CriticalSparseQ2_cert_k3_2k2_parseval
import Theorems.hex_a2.hex_f7.Thm_CriticalSparseQ2_lemma_2_1_parseval_to_involution

open CriticalSparseQ2

theorem solution (i j : Nat) (hi : i < 7) (hj : j < 7) :
    intSum 7 (fun t => scaledInv 3 504 U_k3_2k2 i t * scaledInv 3 504 U_k3_2k2 t j) =
    504 * 504 * delta i j :=
  lemma_2_1_parseval_to_involution 7 3 504 U_k3_2k2 cert_k3_2k2_parseval i j hi hj
