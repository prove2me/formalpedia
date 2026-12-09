-- Prove2me | solution 1 for Airr_9DVAC2.odd_ne_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:45:30.017417+00:00
-- url     : https://prove2.me/submissions/c86e7e75-717d-498a-87db-1ef8e72c18d0

theorem solution : ∀ k m : Nat, 2 * k + 1 ≠ 2 * m
  | 0, 0 => by intro h; exact Nat.noConfusion h
  | 0, m + 1 => by
      intro h
      have h1 : (1 : Nat) = Nat.succ (Nat.succ (2 * m)) := h
      exact Nat.noConfusion h1 (fun h2 => Nat.noConfusion h2)
  | k + 1, 0 => by intro h; exact Nat.noConfusion h
  | k + 1, m + 1 => by
      intro h
      have h1 : Nat.succ (Nat.succ (2 * k + 1)) = Nat.succ (Nat.succ (2 * m)) := h
      have h2 : 2 * k + 1 = 2 * m := Nat.noConfusion h1 (fun h' => Nat.noConfusion h' id)
      exact solution k m h2
