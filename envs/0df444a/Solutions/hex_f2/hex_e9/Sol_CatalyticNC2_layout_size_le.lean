-- Prove2me | solution 1 for CatalyticNC2.layout_size_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:40:15.014428+00:00
-- url     : https://prove2.me/submissions/c9ad2713-13f0-4605-95bc-e5fb28964109

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout

open CatalyticNC2

theorem solution :
    ∃ k : ℕ, ∀ (ly : Layout) (n : ℕ), 2 ≤ n → ly.G ≤ n →
      ly.size ≤ (ly.L + 1) * n ^ k * 2 ^ (k * ly.b) := by
  refine ⟨300, ?_⟩
  rintro ⟨G, b, L⟩ n hn hG
  simp only [Layout.size, Layout.block, Layout.E, Layout.W]
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have h1 : (2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128 = 2 ^ 128 * 2 ^ (256 * b) := by ring
  have h2 : (2 : ℕ) ^ 128 ≤ n ^ 128 := Nat.pow_le_pow_left hn 128
  have h3 : 2 ^ (300 * b) = 2 ^ b * 2 ^ (256 * b) * 2 ^ (43 * b) := by ring
  have h4 : n ^ 300 = n * n ^ 128 * n ^ 170 * n := by ring
  have hA : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hC : 1 ≤ 2 ^ (256 * b) := Nat.one_le_two_pow
  have hD : 1 ≤ 2 ^ (43 * b) := Nat.one_le_two_pow
  have hP : 1 ≤ n ^ 128 := Nat.one_le_pow _ _ (by omega)
  have hQ : 1 ≤ n ^ 170 := Nat.one_le_pow _ _ (by omega)
  rw [h1, h3, h4]
  generalize 2 ^ b = A at *
  generalize 2 ^ (256 * b) = C at *
  generalize 2 ^ (43 * b) = D at *
  generalize n ^ 128 = P at *
  generalize n ^ 170 = Q at *
  generalize (2 : ℕ) ^ 128 = T at *
  have hX : 1 ≤ A * P * C := Nat.mul_pos (Nat.mul_pos hA hP) hC
  have hQD : 2 ≤ Q * D * n := by
    calc 2 ≤ n := hn
      _ = 1 * n := (Nat.one_mul n).symm
      _ ≤ Q * D * n := Nat.mul_le_mul (Nat.mul_pos hQ hD) le_rfl
  calc (L + 1) * G + L * b * G * (T * C)
      ≤ (L + 1) * n + (L + 1) * A * n * (P * C) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hG)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ L) hb) hG)
            (Nat.mul_le_mul h2 le_rfl))
    _ = (L + 1) * n * 1 + (L + 1) * n * (A * P * C) := by ring
    _ ≤ (L + 1) * n * (A * P * C) + (L + 1) * n * (A * P * C) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hX) le_rfl
    _ = (L + 1) * n * (A * P * C) * 2 := by ring
    _ ≤ (L + 1) * n * (A * P * C) * (Q * D * n) := Nat.mul_le_mul le_rfl hQD
    _ = (L + 1) * (n * P * Q * n) * (A * C * D) := by ring
