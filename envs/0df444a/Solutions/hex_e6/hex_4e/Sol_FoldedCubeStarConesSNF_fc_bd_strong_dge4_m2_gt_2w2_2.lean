-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_bd_strong_dge4_m2_gt_2w2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:23:17.641376+00:00
-- url     : https://prove2.me/submissions/ebb8c366-e79c-4fa7-8c8e-3d0e4a44f239

import Mathlib
theorem solution (d m : Nat) (hd : 4 ≤ d) (hm : 2 ≤ m) :
    2 * ((d + 2) * (d + 2) * m - (d + 3) * (d + 3)) < 2 ^ d * ((d + 1) * (m - 1) - 2) := by
  have h2 : d * d ≤ 2 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; nlinarith
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = d*d + c := ⟨2^d - (d*d), by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
  have hk : k + 2 - 1 = k + 1 := by omega
  have e1 : (e+4 + 2) * (e+4 + 2) * (k + 2) - (e+4 + 3) * (e+4 + 3)
      = (e*e+12*e+36)*k + (e*e+10*e+23) := by
    apply Nat.sub_eq_of_eq_add; ring
  have e2 : (e+4 + 1) * (k + 1) - 2 = (e+5)*k + (e+3) := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [hk, e1, e2, hc]
  nlinarith [Nat.zero_le c, Nat.zero_le k, Nat.zero_le e, Nat.zero_le (c*k), Nat.zero_le (c*e), Nat.zero_le (e*k), Nat.zero_le (e*e*k), Nat.zero_le (e*e)]
