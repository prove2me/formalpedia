-- Prove2me | solution 2 for Airr_9V3RX7.monotone_tower_envelope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:21:32.768976+00:00
-- url     : https://prove2.me/submissions/b983abfa-2403-43cc-991c-8c7b6d503a95

theorem solution :
    ∀ a b c : Nat, a ≤ b → c * a ≤ c * b :=
  fun _ _ c h => Nat.mul_le_mul_left c h
