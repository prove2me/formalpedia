-- Prove2me | solution 1 for HammingJohnsonCore.johnson_gcd_dvd_n_minus_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:30:45.164339+00:00
-- url     : https://prove2.me/submissions/6d62def7-728b-4292-9308-85dccf7ef34f

theorem solution (n k : Nat) (hk : k ≤ n) :
    Nat.gcd n k ∣ (n - k) := by
  have h1 : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have h2 : Nat.gcd n k ∣ k := Nat.gcd_dvd_right n k
  exact (Nat.dvd_sub_iff_left hk h2).mpr h1
