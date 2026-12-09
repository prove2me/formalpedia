-- Prove2me | solution 1 for DistanceLaplacianCritical.rooks_transmission_factor_a
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:06:37.898498+00:00
-- url     : https://prove2.me/submissions/9005ea52-05cf-4184-be35-7024474ed47a

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V
import Theorems.hex_98.hex_51.Thm_DistanceLaplacianCritical_rooks_transmission_factor_b

open DistanceLaplacianCritical

theorem solution (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (b * (a - 1) + a * (b - 1)) + a = b * (2 * a - 1) := by
  have h := rooks_transmission_factor_b b a hb ha
  have hcomm : a * (b - 1) + b * (a - 1) = b * (a - 1) + a * (b - 1) := Nat.add_comm _ _
  omega
