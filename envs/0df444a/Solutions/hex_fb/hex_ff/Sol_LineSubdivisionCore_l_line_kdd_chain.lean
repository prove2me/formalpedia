-- Prove2me | solution 1 for LineSubdivisionCore.l_line_kdd_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:48:38.491203+00:00
-- url     : https://prove2.me/submissions/fd53a841-d9c2-4245-a617-73dd8e30e74b

theorem solution (d : Nat) :
    (2 * d) ∣ (2 * d * d) :=
  Nat.dvd_mul_right (2 * d) d
