-- Prove2me | solution 1 for SignlessIncidenceSNFCore.turan_q_div_step3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:05:21.05178+00:00
-- url     : https://prove2.me/submissions/4652b198-9b0c-4d1d-b7f6-3e984ef04016

theorem solution (a P : Nat) :
    P ∣ (a - 2) * P ∧ ((a - 2) * P) ∣ (2 * ((a - 2) * P)) :=
  ⟨Nat.dvd_mul_left P (a - 2), Nat.dvd_mul_left ((a - 2) * P) 2⟩
