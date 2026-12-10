-- Prove2me | solution 1 for YM187.my_add_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:29:06.796193+00:00
-- url     : https://prove2.me/submissions/44458997-8f94-4d67-a028-f408287b99e8

theorem solution : ∀ a : Nat, a + 0 = a
  | _ => rfl
