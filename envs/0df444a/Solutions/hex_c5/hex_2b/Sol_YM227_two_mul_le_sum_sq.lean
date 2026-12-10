-- Prove2me | solution 1 for YM227.two_mul_le_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:24:08.245509+00:00
-- url     : https://prove2.me/submissions/bbc636cc-383b-4a15-8bf5-76f717bf5032

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z
import Theorems.hex_fd.hex_9c.Thm_YM227_add_comm_z
import Theorems.hex_f6.hex_dd.Thm_YM227_add_le_add_z
import Theorems.hex_0f.hex_ae.Thm_YM227_le_refl_z
import Theorems.hex_ba.hex_ad.Thm_YM227_mul_add_z
import Theorems.hex_01.hex_83.Thm_YM227_succ_mul_z
import Theorems.hex_9f.hex_a6.Thm_YM227_two_mul_z
import Theorems.hex_9e.hex_5d.Thm_YM227_zero_add_z
import Theorems.hex_01.hex_cf.Thm_YM227_zero_mul_z

open YM227

theorem solution (a b : Nat) : 2 * (a * b) <= a * a + b * b := by
  induction a generalizing b with
  | zero =>
    rw [zero_mul_z, zero_mul_z, zero_add_z]
    exact Nat.zero_le _
  | succ m ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero]
      exact Nat.zero_le _
    | succ k =>
      have hih := ih k
      -- (m+1)*(m+1) + (k+1)*(k+1) = (m*m + k*k) + 2*m + 2*k + 2
      -- 2*((m+1)*(k+1)) = 2*(m*k) + 2*m + 2*k + 2
      have hl : 2 * ((m + 1) * (k + 1)) = (2 * (m * k) + (2 * m + 2 * k)) + 2 := by
        have e1 : (m + 1) * (k + 1) = (m * k + (m + k)) + 1 := by
          have s1 : (m + 1) * (k + 1) = (m + 1) * k + (m + 1) := rfl
          have s2 : (m + 1) * k = m * k + k := succ_mul_z m k
          rw [s1, s2]
          have s3 : (m * k + k) + (m + 1) = ((m * k + k) + m) + 1 := (add_assoc_z (m * k + k) m 1).symm
          have s4 : (m * k + k) + m = m * k + (m + k) :=
            Eq.trans (add_assoc_z (m * k) k m) (congrArg (m * k + ·) (add_comm_z k m))
          rw [s3, s4]
        rw [e1, mul_add_z, mul_add_z, mul_add_z]
      have hr : (m + 1) * (m + 1) + (k + 1) * (k + 1) = ((m * m + k * k) + (2 * m + 2 * k)) + 2 := by
        have sq (t : Nat) : (t + 1) * (t + 1) = (t * t + 2 * t) + 1 := by
          have s1 : (t + 1) * (t + 1) = (t + 1) * t + (t + 1) := rfl
          rw [s1, succ_mul_z t t]
          have s2 : (t * t + t) + (t + 1) = ((t * t + t) + t) + 1 := (add_assoc_z (t * t + t) t 1).symm
          rw [s2, add_assoc_z (t * t) t t, (two_mul_z t).symm]
        rw [sq m, sq k]
        -- ((m*m + 2*m) + 1) + ((k*k + 2*k) + 1) = ((m*m + k*k) + (2*m + 2*k)) + 2
        have swap4 (p q r s : Nat) : (p + q) + (r + s) = (p + r) + (q + s) := by
          rw [add_assoc_z p q (r + s), ← add_assoc_z q r s, add_comm_z q r, add_assoc_z r q s, ← add_assoc_z p r (q + s)]
        rw [swap4 (m * m + 2 * m) 1 (k * k + 2 * k) 1]
        rw [swap4 (m * m) (2 * m) (k * k) (2 * k)]
      rw [hl, hr]
      exact add_le_add_z (add_le_add_z hih (le_refl_z (2 * m + 2 * k))) (le_refl_z 2)
