-- Prove2me | solution 1 for YMAdjointStringBreaking.noncube_incidence_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:28:35.798998+00:00
-- url     : https://prove2.me/submissions/4a3c2621-2556-456c-b74c-1d9bf33f8754

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution (k : Nat) (hk : 1 <= k)
    (hpair : 3 * k <= k * (k - 1)) : 4 <= k := by
  match k with
  | 0 => exact absurd hk (Nat.not_succ_le_zero 0)
  | 1 => exact absurd hpair (by decide)
  | 2 => exact absurd hpair (by decide)
  | 3 => exact absurd hpair (by decide)
  | n + 4 => exact Nat.le_add_left 4 n
