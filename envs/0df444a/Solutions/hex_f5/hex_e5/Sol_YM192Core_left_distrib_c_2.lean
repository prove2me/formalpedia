-- Prove2me | solution 2 for YM192Core.left_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:41:07.69333+00:00
-- url     : https://prove2.me/submissions/52c1a9ac-5511-4bac-b388-fdb2fbf98a02

import Theorems.hex_94.hex_ae.Thm_YM192Core_add_assoc_c

open YM192Core

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 =>
    calc a * (b + (c + 1))
      _ = a * (b + c) + a := rfl
      _ = (a * b + a * c) + a := congrArg (· + a) (solution a b c)
      _ = a * b + (a * c + a) := add_assoc_c (a * b) (a * c) a
