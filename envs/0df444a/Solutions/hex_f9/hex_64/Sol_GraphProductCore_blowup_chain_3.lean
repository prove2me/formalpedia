-- Prove2me | solution 1 for GraphProductCore.blowup_chain_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:32:39.813487+00:00
-- url     : https://prove2.me/submissions/32c34d4f-061e-42ca-adf5-1f7336416f3f

theorem solution (a m s : Nat) :
    (a * m * m) ∣ (a * m * m * s) :=
  Nat.dvd_mul_right (a * m * m) s
