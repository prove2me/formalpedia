-- Prove2me | solution 1 for FrontierF132.odd_cycle_mu_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:00:55.44819+00:00
-- url     : https://prove2.me/submissions/438cbf1c-f408-4a5e-ac5d-6a493895dc09

theorem solution (m : Nat) :
    2 ∣ m * (m + 1) := by
  have hdm : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · refine ⟨(m / 2) * (m + 1), ?_⟩
    have hm2 : m = 2 * (m / 2) := by omega
    calc
      m * (m + 1) = (2 * (m / 2)) * (m + 1) := congrArg (· * (m + 1)) hm2
      _ = 2 * ((m / 2) * (m + 1)) := Nat.mul_assoc 2 (m / 2) (m + 1)
  · refine ⟨m * ((m / 2) + 1), ?_⟩
    have hm2 : m + 1 = 2 * ((m / 2) + 1) := by omega
    rw [hm2, Nat.mul_left_comm]
