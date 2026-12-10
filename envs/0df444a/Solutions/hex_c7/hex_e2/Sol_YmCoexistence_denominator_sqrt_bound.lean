-- Prove2me | solution 1 for YmCoexistence.denominator_sqrt_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:25:54.491874+00:00
-- url     : https://prove2.me/submissions/cbb911ce-d3ec-4ac4-b0ce-e4daeb69416d

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (d t : Nat) (h : t ≤ 2 * d) :
    (2 * d - t) * (2 * d - t) ≤ (2 * d) * (2 * d - t) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
