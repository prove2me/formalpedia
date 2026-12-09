-- Prove2me | solution 1 for MagneticBrouwerK43.thm8_universal_k2_and_join_padding
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:21:25.38681+00:00
-- url     : https://prove2.me/submissions/390448f5-17b2-41e2-bc8c-b3ac70c6ee50

theorem solution (k S0 e0 N0 k0 r : Int) (hk : 2 ≤ k) :
    ((k * k + 8 * k) - (k + 2) * (k + 2) = 4 * (k - 1)) ∧
    ((k + 2) * (k + 2) < k * k + 8 * k) ∧
    (2 * (S0 + r * k0 + r * (r - 1) + r * N0) - (2 * e0 + 2 * (r * N0) + r * (r - 1))
      - (k0 + r) * (k0 + r + 1) = (2 * S0 - 2 * e0 - k0 * (k0 + 1)) - 2 * r) := by
  have ha : (k * k + 8 * k) - (k + 2) * (k + 2) = 4 * (k - 1) := by
    simp only [Int.add_mul, Int.mul_add]; have : k * 2 = 2 * k := Int.mul_comm k 2; omega
  have hb : (k + 2) * (k + 2) < k * k + 8 * k := by omega
  have hc : 2 * (S0 + r * k0 + r * (r - 1) + r * N0) - (2 * e0 + 2 * (r * N0) + r * (r - 1))
      - (k0 + r) * (k0 + r + 1) = (2 * S0 - 2 * e0 - k0 * (k0 + 1)) - 2 * r := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have : k0 * r = r * k0 := Int.mul_comm k0 r
    omega
  exact ⟨ha, hb, hc⟩
