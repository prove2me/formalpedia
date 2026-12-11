-- Prove2me | solution 1 for RechtReSharp.k2_threshold_failure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:39:24.938756+00:00
-- url     : https://prove2.me/submissions/82b0aa5c-5462-4b79-97fd-f9fda13cd502

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_a1.hex_76.Thm_RechtReSharp_k2_threshold_factorization

open RechtReSharp

theorem solution (n p q : Int)
    (hlt : n * (q - p) < 2 * q) (hgt : 2 * q < n * (q + p)) :
    n * n * (q * q - p * p) < 4 * (n - 1) * q * q := by
  have h1 : 0 < (2 * q - n * (q - p)) * (n * (q + p) - 2 * q) :=
    Int.mul_pos (by omega) (by omega)
  have hfac := k2_threshold_factorization n p q
  have hrel : 4 * (n - 1) * q * q - n * n * (q * q - p * p) =
      (2 * q - n * (q - p)) * (n * (q + p) - 2 * q) := by grind
  omega
