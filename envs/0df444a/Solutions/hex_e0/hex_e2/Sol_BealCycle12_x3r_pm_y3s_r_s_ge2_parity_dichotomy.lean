-- Prove2me | solution 1 for BealCycle12.x3r_pm_y3s_r_s_ge2_parity_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:48:33.137724+00:00
-- url     : https://prove2.me/submissions/c628b4b4-0ae1-4a82-bad3-880e1013146e

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem solution
    (x y : Int) (r s : Nat) (hr : r ≥ 2) (hs : s ≥ 2) :
    (x % 2 = 0 → (x ^ r) % 4 = 0) ∧
    (y % 2 = 0 → (y ^ s) % 4 = 0) ∧
    (x % 2 ≠ 0 → y % 2 ≠ 0 → (x ^ r) ^ 3 % 2 ≠ 0 ∧ (y ^ s) ^ 3 % 2 ≠ 0 ∧
      ((x ^ r) ^ 3 + (y ^ s) ^ 3) % 2 = 0 ∧ ((x ^ r) ^ 3 - (y ^ s) ^ 3) % 2 = 0) := by
  have even_pow_div4 : ∀ (u : Int) (k : Nat), k ≥ 2 → u % 2 = 0 → (u ^ k) % 4 = 0 := by
    intro u k hk hu
    have hk2 : k = (k - 2) + 2 := by omega
    rw [hk2, Int.pow_add]
    have hu2 : (u ^ 2) % 4 = 0 := by
      have hq : u = 2 * (u / 2) := by omega
      rw [hq, Int.mul_pow]
      have h22 : (2 : Int) ^ 2 = 4 := by decide
      rw [h22, Int.mul_emod]
      simp
    rw [Int.mul_emod, hu2]
    simp
  have odd_pow_odd : ∀ (u : Int) (k : Nat), u % 2 ≠ 0 → (u ^ k) % 2 ≠ 0 := by
    intro u k hu
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [Int.pow_succ, Int.mul_emod]
      have h1 : (u ^ k') % 2 = 1 := by omega
      have h2 : u % 2 = 1 := by omega
      rw [h1, h2]
      decide
  refine ⟨even_pow_div4 x r hr, even_pow_div4 y s hs, ?_⟩
  intro hx hy
  have hxr : (x ^ r) % 2 ≠ 0 := odd_pow_odd x r hx
  have hys : (y ^ s) % 2 ≠ 0 := odd_pow_odd y s hy
  have hx3 : ((x ^ r) ^ 3) % 2 ≠ 0 := odd_pow_odd (x ^ r) 3 hxr
  have hy3 : ((y ^ s) ^ 3) % 2 ≠ 0 := odd_pow_odd (y ^ s) 3 hys
  refine ⟨hx3, hy3, ?_, ?_⟩ <;> omega
