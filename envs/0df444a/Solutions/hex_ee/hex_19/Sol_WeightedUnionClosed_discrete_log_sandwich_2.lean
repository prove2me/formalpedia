-- Prove2me | solution 2 for WeightedUnionClosed.discrete_log_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:41:29.771596+00:00
-- url     : https://prove2.me/submissions/db69a8ac-3aab-4cd6-8a3b-3010e030637e

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (a b : Nat) (hab : a ≤ b) :
    (b - a) * a ≤ (b - a) * b :=
  Nat.mul_le_mul_left (b - a) hab
