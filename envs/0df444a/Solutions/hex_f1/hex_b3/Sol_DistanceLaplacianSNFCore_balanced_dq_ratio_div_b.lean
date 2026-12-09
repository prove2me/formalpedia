-- Prove2me | solution 1 for DistanceLaplacianSNFCore.balanced_dq_ratio_div_b
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:53:34.310998+00:00
-- url     : https://prove2.me/submissions/7b6b4d12-20b7-4c99-ae57-59cee9a83c46

import Theorems.hex_1a.hex_4d.Thm_DistanceLaplacianSNFCore_gcd_four_mod

open DistanceLaplacianSNFCore

theorem solution (k m : Nat) (hk : 2 <= k) (hm : 2 <= m) :
    (Nat.gcd 4 ((k + 1) * m) / Nat.gcd 4 (k + 1)) ∣ ((k + 2) * m - 4) := by
  have hk4 : (k + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hm4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
  have hb_ge : 4 <= (k + 2) * m := by
    have : 2 * 2 <= (k + 2) * m := Nat.mul_le_mul (by omega) hm
    omega
  rw [gcd_four_mod (k + 1), gcd_four_mod ((k + 1) * m), Nat.mul_mod]
  have hmod_b : ((k + 2) * m - 4) % 4 = (((k + 1) % 4 + 1) * (m % 4)) % 4 := by
    have h2 : ((k + 2) * m - 4) % 4 = ((k + 2) * m) % 4 := by omega
    rw [h2, Nat.mul_mod]
    have h3 : (k + 2) % 4 = ((k + 1) % 4 + 1) % 4 := by omega
    rw [h3, Nat.mod_mul_mod]
  have hd_le : ∀ r1 r2 : Nat, r1 < 4 -> r2 < 4 ->
      (Nat.gcd 4 ((r1 * r2) % 4) / Nat.gcd 4 r1) ∣ 4 ∧
      (Nat.gcd 4 ((r1 * r2) % 4) / Nat.gcd 4 r1) ∣ (((r1 + 1) * r2) % 4) := by
    intro r1 r2 hr1 hr2
    match r1, r2 with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide
  have ⟨hdiv4, hdivrem⟩ := hd_le ((k + 1) % 4) (m % 4) hk4 hm4
  rw [← hmod_b] at hdivrem
  have hdecomp : (k + 2) * m - 4 = 4 * (((k + 2) * m - 4) / 4) + ((k + 2) * m - 4) % 4 := by
    omega
  rw [hdecomp]
  exact Nat.dvd_add (Nat.dvd_trans hdiv4 (Nat.dvd_mul_right 4 _)) hdivrem
