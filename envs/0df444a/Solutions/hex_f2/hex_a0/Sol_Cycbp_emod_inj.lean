-- Prove2me | solution 1 for Cycbp.emod_inj
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:09:43.504301+00:00
-- url     : https://prove2.me/submissions/e2ff4ec5-5095-4a01-b8e1-eff2729ea2fc

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Mathlib.Data.Int.ModEq

open SimpleGraph

theorem solution {k : ℕ} (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k)
    (hy0 : lo ≤ y) (hy1 : y < lo + k) (h : x % k = y % k) : x = y := by
  have hkI : (0 : ℤ) < k := by exact_mod_cast hk
  have hdvd : (k : ℤ) ∣ y - x := Int.modEq_iff_dvd.mp h
  obtain ⟨t, ht⟩ := hdvd
  by_contra hne
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    omega
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · have hle : (k : ℤ) * t ≤ (k : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) hkI.le
    omega
  · have hge : (k : ℤ) * 1 ≤ (k : ℤ) * t :=
      mul_le_mul_of_nonneg_left (by omega) hkI.le
    omega
