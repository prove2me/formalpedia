-- Prove2me | solution 1 for RechtReSharp.k2_threshold_sufficient
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:39:08.176228+00:00
-- url     : https://prove2.me/submissions/d937b005-0975-4380-8953-e2de420c73f7

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_a1.hex_76.Thm_RechtReSharp_k2_threshold_factorization

open RechtReSharp

theorem solution (n p q : Int) (hn : 0 <= n) (hp : 0 <= p)
    (hge : 2 * q <= n * (q - p)) :
    4 * (n - 1) * q * q <= n * n * (q * q - p * p) := by
  have h1 : 0 <= n * (q - p) - 2 * q := by omega
  have hnp : 0 <= n * p := Int.mul_nonneg hn hp
  have h2 : n * (q + p) - n * (q - p) = 2 * (n * p) := by grind
  have h3 : 0 <= n * (q + p) - 2 * q := by omega
  have hprod : 0 <= (n * (q - p) - 2 * q) * (n * (q + p) - 2 * q) := Int.mul_nonneg h1 h3
  have hfac := k2_threshold_factorization n p q
  have hdiff : n * n * (q * q - p * p) - 4 * (n - 1) * q * q =
      n * n * (q * q - p * p) - 4 * n * q * q + 4 * q * q := by grind
  omega
