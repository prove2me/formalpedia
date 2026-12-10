-- Prove2me | solution 1 for YM191Core.zero_add_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:28:41.565999+00:00
-- url     : https://prove2.me/submissions/c0c3a731-a296-4d27-8b42-cb59147e52f0

theorem solution : ∀ a : Nat, 0 + a = a := by
  intro a; omega
