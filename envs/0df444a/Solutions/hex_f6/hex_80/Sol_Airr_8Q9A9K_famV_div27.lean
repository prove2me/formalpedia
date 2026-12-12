-- Prove2me | solution 1 for Airr_8Q9A9K.famV_div27
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:24:47.693052+00:00
-- url     : https://prove2.me/submissions/f9e4c708-9f5e-4f68-a576-3089c13e2d34

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_8c.hex_f9.Thm_Airr_8Q9A9K_int_add_emod_congr
import Theorems.hex_87.hex_2c.Thm_Airr_8Q9A9K_int_mul_emod_congr
import Theorems.hex_76.hex_cb.Thm_Airr_8Q9A9K_int_pow_emod
import Theorems.hex_09.hex_4d.Thm_Airr_8Q9A9K_mod27_famV_check

open Airr_8Q9A9K

theorem solution (x y z27 : Int) (hy3 : ¬(3 ∣ y))
    (heq27 : x ^ 3 + y ^ 4 = 27 * z27) : (3 * x + 2 * y ^ 2 + 1) % 27 = 0 := by
  have hmod27 : (x ^ 3 + y ^ 4) % 27 = 0 := by omega
  have hmod27' : ((x % 27) ^ 3 + (y % 27) ^ 4) % 27 = 0 := by
    rw [Int.add_emod, int_pow_emod x 3 27, int_pow_emod y 4 27] at hmod27
    rw [Int.add_emod]; exact hmod27
  have h3x := int_mul_emod_congr (rfl : (3 : Int) % 27 = 3 % 27) (Int.emod_emod x 27).symm
  have h2y := int_mul_emod_congr (rfl : (2 : Int) % 27 = 2 % 27) (int_pow_emod y 2 27)
  have hgoal : (3 * x + 2 * y ^ 2 + 1) % 27 = (3 * (x % 27) + 2 * (y % 27) ^ 2 + 1) % 27 := by
    exact int_add_emod_congr (int_add_emod_congr h3x h2y) rfl
  rw [hgoal]
  have hx_lo : 0 ≤ x % 27 := Int.emod_nonneg x (by decide)
  have hx_hi : x % 27 < 27 := Int.emod_lt_of_pos x (by decide)
  have hy_lo : 0 ≤ y % 27 := Int.emod_nonneg y (by decide)
  have hy_hi : y % 27 < 27 := Int.emod_lt_of_pos y (by decide)
  have hy_nz : (y % 27) % 3 ≠ 0 := fun hz => hy3 ⟨y / 3, by omega⟩
  let fx : Fin 27 := ⟨(x % 27).toNat, by omega⟩
  let fy : Fin 27 := ⟨(y % 27).toNat, by omega⟩
  have hfx : (fx.val : Int) = x % 27 := Int.toNat_of_nonneg hx_lo
  have hfy : (fy.val : Int) = y % 27 := Int.toNat_of_nonneg hy_lo
  have hcond : (fx.val ^ 3 + fy.val ^ 4) % 27 = 0 := by
    have hcast : ((fx.val ^ 3 + fy.val ^ 4 : Nat) : Int) = (x % 27) ^ 3 + (y % 27) ^ 4 := by
      rw [← hfx, ← hfy]; simp only [Int.natCast_add, Int.natCast_pow]
    omega
  have hres := mod27_famV_check fx fy (by omega) hcond
  have hcast2 : ((3 * fx.val + 2 * fy.val ^ 2 + 1 : Nat) : Int) =
                3 * (x % 27) + 2 * (y % 27) ^ 2 + 1 := by
    rw [← hfx, ← hfy]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; rfl
  rw [← hcast2]
  have hcm : (((3 * fx.val + 2 * fy.val ^ 2 + 1 : Nat) : Int) % 27) =
             (((3 * fx.val + 2 * fy.val ^ 2 + 1) % 27 : Nat) : Int) := by omega
  rw [hcm, hres]; rfl
