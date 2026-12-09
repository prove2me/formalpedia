-- Prove2me | solution 1 for DistanceLaplacianCritical.multipartite_g1_div_d_dvd_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:05:47.980857+00:00
-- url     : https://prove2.me/submissions/eb15de8b-1fd9-4018-bd9e-db442e9730ac

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (r N g1 : Nat)
    (hdvd : g1 ∣ (1 + r) * N) :
    (g1 / Nat.gcd (1 + r) g1) ∣ N := by
  by_cases hg : g1 = 0
  · subst hg
    rcases hdvd with ⟨k, hk⟩
    have hmul0 : (1 + r) * N = 0 := by simpa using hk
    have hN0 : N = 0 := by
      rcases Nat.mul_eq_zero.mp hmul0 with h1 | h2
      · omega
      · exact h2
    subst hN0
    simp
  · have hr_pos : 0 < 1 + r := by omega
    have hd_pos : 0 < Nat.gcd (1 + r) g1 := Nat.gcd_pos_of_pos_left g1 hr_pos
    have hd_dvd_r : Nat.gcd (1 + r) g1 ∣ (1 + r) := Nat.gcd_dvd_left (1 + r) g1
    have hd_dvd_g : Nat.gcd (1 + r) g1 ∣ g1 := Nat.gcd_dvd_right (1 + r) g1
    have hcop : Nat.Coprime (g1 / Nat.gcd (1 + r) g1) ((1 + r) / Nat.gcd (1 + r) g1) := by
      have hsym := Nat.coprime_div_gcd_div_gcd hd_pos (m := 1 + r) (n := g1)
      exact hsym.symm
    have hmul_dvd : (g1 / Nat.gcd (1 + r) g1) ∣ ((1 + r) / Nat.gcd (1 + r) g1) * N := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hEq : Nat.gcd (1 + r) g1 * (((1 + r) / Nat.gcd (1 + r) g1) * N)
          = Nat.gcd (1 + r) g1 * ((g1 / Nat.gcd (1 + r) g1) * k) := by
        calc
          Nat.gcd (1 + r) g1 * (((1 + r) / Nat.gcd (1 + r) g1) * N)
              = (Nat.gcd (1 + r) g1 * ((1 + r) / Nat.gcd (1 + r) g1)) * N := by rw [Nat.mul_assoc]
          _ = (1 + r) * N := by rw [Nat.mul_div_cancel' hd_dvd_r]
          _ = g1 * k := hk
          _ = (Nat.gcd (1 + r) g1 * (g1 / Nat.gcd (1 + r) g1)) * k := by rw [Nat.mul_div_cancel' hd_dvd_g]
          _ = Nat.gcd (1 + r) g1 * ((g1 / Nat.gcd (1 + r) g1) * k) := by rw [Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hEq
    exact hcop.dvd_of_dvd_mul_left hmul_dvd
