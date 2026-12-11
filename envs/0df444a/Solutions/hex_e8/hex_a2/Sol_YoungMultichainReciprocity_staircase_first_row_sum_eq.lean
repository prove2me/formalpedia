-- Prove2me | solution 1 for YoungMultichainReciprocity.staircase_first_row_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:47:38.454616+00:00
-- url     : https://prove2.me/submissions/c690edbe-da9e-419a-a5a7-2b66b3cfbc21

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution (m k : Nat) (hm : 1 ≤ m) :
    2 * firstRowShiftSum m k k = k * (2 * m + k - 1) := by
  have hgen : ∀ s : Nat, s ≤ k →
      2 * firstRowShiftSum m k s = s * (2 * m + 2 * k - s - 1) := by
    intro s hs
    induction s with
    | zero => simp [firstRowShiftSum]
    | succ t ih =>
      have hih := ih (by omega)
      unfold firstRowShiftSum staircaseShift
      -- Goal: 2 * (firstRowShiftSum m k t + (m - 1 - 0 + (k - 1 - t) + 1)) = (t + 1) * (2m + 2k - (t + 1) - 1)
      have hterm : m - 1 - 0 + (k - 1 - t) + 1 = m + k - 1 - t := by omega
      rw [hterm, Nat.mul_add, hih]
      -- Need: t * (2m + 2k - t - 1) + 2 * (m + k - 1 - t) = (t + 1) * (2m + 2k - t - 2)
      -- Let A = 2m + 2k - t - 2 >= 0! Then 2m + 2k - t - 1 = A + 1 and 2*(m + k - 1 - t) = A - t!
      let A := 2 * m + 2 * k - t - 2
      have hA1 : 2 * m + 2 * k - t - 1 = A + 1 := by omega
      have hA2 : 2 * m + 2 * k - (t + 1) - 1 = A := by omega
      have hA3 : 2 * (m + k - 1 - t) = A - t := by omega
      have htA : t ≤ A := by omega
      rw [hA1, hA2, hA3, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
  have h := hgen k (Nat.le_refl k)
  have hsub : 2 * m + 2 * k - k - 1 = 2 * m + k - 1 := by omega
  rw [hsub] at h
  exact h
