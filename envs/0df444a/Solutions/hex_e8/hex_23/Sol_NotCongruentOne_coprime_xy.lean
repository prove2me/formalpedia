-- Prove2me | solution 1 for NotCongruentOne.coprime_xy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:03:12.032577+00:00
-- url     : https://prove2.me/submissions/887c02a3-0565-4a10-a7cc-bebe37ca8fcd

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
import Theorems.hex_91.hex_06.Thm_NotCongruentOne_Sol_x_ne_zero

set_option autoImplicit true
open NotCongruentOne
namespace NotCongruentOne
theorem _root_.solution {x y z : ℤ} (h : Minimal x y z) : Int.gcd x y = 1 := by
  by_contra hxy
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hxy
  obtain ⟨x1, rfl⟩ := Int.natCast_dvd.mpr hpx
  obtain ⟨y1, rfl⟩ := Int.natCast_dvd.mpr hpy
  have hpz : (p : ℤ) ^ 2 ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← h.1.2.2]
    exact ⟨x1 ^ 4 - y1 ^ 4, by ring⟩
  obtain ⟨z1, rfl⟩ := hpz
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hs : Sol x1 y1 z1 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact h.1.1 (by simp)
    · rintro rfl; exact h.1.2.1 (by simp)
    · have := h.1.2.2
      have hp4 : ((p : ℤ) ^ 4) ≠ 0 := pow_ne_zero 4 hp0
      apply mul_left_cancel₀ hp4
      linear_combination this
  have hx1 : x1 ≠ 0 := hs.x_ne_zero
  apply Nat.le_lt_asymm (h.2 _ _ _ hs)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have := hp.one_lt
  have : 0 < x1.natAbs := Int.natAbs_pos.mpr hx1
  nlinarith
end NotCongruentOne
