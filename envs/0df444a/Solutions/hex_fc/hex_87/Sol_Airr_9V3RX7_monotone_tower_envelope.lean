-- Prove2me | solution 1 for Airr_9V3RX7.monotone_tower_envelope
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:20:46.171932+00:00
-- url     : https://prove2.me/submissions/823bcc85-78ea-4fe6-a549-4a19bd82b9ca

theorem solution :
    ∀ a b c : Nat, a ≤ b → c * a ≤ c * b := by
  intro a b c h
  exact Nat.mul_le_mul_left c h
