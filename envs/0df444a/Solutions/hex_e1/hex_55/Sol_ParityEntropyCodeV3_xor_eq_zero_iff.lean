-- Prove2me | solution 1 for ParityEntropyCodeV3.xor_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:56:34.54747+00:00
-- url     : https://prove2.me/submissions/1d1e55a2-6a6e-4f90-8d44-cef877e71c7f

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (a b : Nat) : (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h; have := congrArg (· ^^^ b) h; simpa [Nat.xor_assoc] using this
  · intro h; subst h; exact Nat.xor_self a
