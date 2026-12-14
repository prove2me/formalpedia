-- Prove2me | solution 1 for IntegerBoxSieve.residue_classes_positive_proportion
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:20:03.122687+00:00
-- url     : https://prove2.me/submissions/c2584bef-17f8-494b-8970-a9adc002f5ba

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Theorems.hex_df.hex_4a.Thm_IntegerBoxSieve_card_mul_div_pow_le_boxCount

set_option autoImplicit false


section



namespace IntegerBoxSieve





private theorem card_box (σ : Type*) [Fintype σ] (N : ℕ) :
    (box σ N).card = (2*N+1)^Fintype.card σ := by
  classical
  have h : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [box,h]









/-- A uniform lower bound on the proportion in boxes with side length at
least twice the modulus. -/
theorem _root_.solution {σ : Type*} [Fintype σ] (m : ℕ) [NeZero m]
    (A : Finset (σ → ZMod m)) (N : ℕ) (hN : m ≤ N) :
    ((A.card : ℚ) / ((2*m : ℕ) : ℚ)^Fintype.card σ) * (box σ N).card ≤
      (boxCount (fun s => reduce m s ∈ A) N : ℚ) := by
  let L := 2*N+1
  let q := L/m
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by dsimp [L]; omega)
  have hr : L % m < m := Nat.mod_lt _ hm
  have hmq : m ≤ m*q := by simpa using Nat.mul_le_mul_left m hq
  have hL : L ≤ 2*m*q := by
    have hd := Nat.mod_add_div L m
    change L % m + m*q = L at hd
    rw [Nat.mul_assoc]
    omega
  have hpos : 0 < (((2*m : ℕ) : ℚ)^Fintype.card σ) := by positivity
  have hbase : (L : ℚ) ≤ ((2*m : ℕ) : ℚ)*q := by exact_mod_cast hL
  have hpow : (L : ℚ)^Fintype.card σ ≤
      ((2*m : ℕ) : ℚ)^Fintype.card σ*(q : ℚ)^Fintype.card σ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hle : (L : ℚ)^Fintype.card σ / ((2*m : ℕ) : ℚ)^Fintype.card σ ≤
      (q : ℚ)^Fintype.card σ := (div_le_iff₀ hpos).mpr (by rwa [mul_comm])
  have hcount := card_mul_div_pow_le_boxCount m A N
  rw [card_box,Nat.cast_pow]
  change ((A.card : ℚ) / ((2*m : ℕ) : ℚ)^Fintype.card σ) * (L : ℚ)^Fintype.card σ ≤ _
  calc
    _ = (A.card : ℚ)*((L : ℚ)^Fintype.card σ / ((2*m : ℕ) : ℚ)^Fintype.card σ) := by
      dsimp only [L]
      ring
    _ ≤ (A.card : ℚ)*(q : ℚ)^Fintype.card σ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ _ := by exact_mod_cast hcount















end IntegerBoxSieve

end
