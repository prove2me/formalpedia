-- Prove2me | solution 1 for DistanceLaplacianCritical.hamming_row0_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:09:14.675921+00:00
-- url     : https://prove2.me/submissions/e80746bd-86bc-43c4-b66a-dfec7fc060cc

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (d q w : Nat) (hq : 1 ≤ q) (hw : w ≤ d) :
    d * (q - 1) + w + (d - w) = d * q := by
  have h1 : d * (q - 1) + d = d * q := by
    rcases q with _ | q'; · omega
    simp [Nat.mul_succ]
  omega
