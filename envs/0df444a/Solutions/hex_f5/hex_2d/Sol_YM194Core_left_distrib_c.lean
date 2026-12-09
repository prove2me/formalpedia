-- Prove2me | solution 1 for YM194Core.left_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:57:08.982505+00:00
-- url     : https://prove2.me/submissions/6a21e7cd-c808-4eb5-958f-c90cac5f90c3

import Theorems.hex_3d.hex_0e.Thm_YM194Core_add_assoc_c

open YM194Core

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 =>
    calc a * (b + (c + 1))
      _ = a * (b + c) + a := rfl
      _ = (a * b + a * c) + a := congrArg (· + a) (solution a b c)
      _ = a * b + (a * c + a) := add_assoc_c (a * b) (a * c) a
