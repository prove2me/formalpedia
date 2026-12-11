-- Prove2me | solution 1 for WeightedUnionClosed.discrete_log_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:39:16.209223+00:00
-- url     : https://prove2.me/submissions/28a032bd-2376-49a7-b4cf-fa3c244cd2fa

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (a b : Nat) (hab : a ≤ b) :
    (b - a) * a ≤ (b - a) * b := Nat.mul_le_mul_left _ hab
