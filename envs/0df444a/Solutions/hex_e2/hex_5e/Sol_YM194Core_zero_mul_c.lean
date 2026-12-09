-- Prove2me | solution 1 for YM194Core.zero_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:56:19.229497+00:00
-- url     : https://prove2.me/submissions/f2a8f610-e24a-4cc4-9340-bf97b67ac314

theorem solution : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => solution a
