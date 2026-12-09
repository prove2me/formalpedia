-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.three_part_seidel_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:55:37.2104+00:00
-- url     : https://prove2.me/submissions/70336e94-2c2c-40c7-a603-fe415cf2609c

theorem solution (m1 m2 m3 c1 c2 c3 : Nat) :
    Nat.gcd c1 (Nat.gcd c2 c3) ∣ (m1 * c2 * c3 + m2 * c1 * c3 + m3 * c1 * c2) := by
  let g := Nat.gcd c1 (Nat.gcd c2 c3)
  have hg1 : g ∣ c1 := Nat.gcd_dvd_left c1 (Nat.gcd c2 c3)
  have hg23 : g ∣ Nat.gcd c2 c3 := Nat.gcd_dvd_right c1 (Nat.gcd c2 c3)
  have hg2 : g ∣ c2 := Nat.dvd_trans hg23 (Nat.gcd_dvd_left c2 c3)
  have h1 : g ∣ m1 * c2 * c3 :=
    Nat.dvd_trans hg2 (Nat.dvd_trans (Nat.dvd_mul_left c2 m1) (Nat.dvd_mul_right (m1 * c2) c3))
  have h2 : g ∣ m2 * c1 * c3 :=
    Nat.dvd_trans hg1 (Nat.dvd_trans (Nat.dvd_mul_left c1 m2) (Nat.dvd_mul_right (m2 * c1) c3))
  have h3 : g ∣ m3 * c1 * c2 :=
    Nat.dvd_trans hg1 (Nat.dvd_trans (Nat.dvd_mul_left c1 m3) (Nat.dvd_mul_right (m3 * c1) c2))
  exact Nat.dvd_add (Nat.dvd_add h1 h2) h3
