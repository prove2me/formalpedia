-- Prove2me | solution 1 for RamanujanNested.exists_ceiling_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:56:04.749718+00:00
-- url     : https://prove2.me/submissions/b4fd3a12-a651-4eb8-b9d3-2b01899df06e

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    ∃ r : ℝ, 0 ≤ r ∧ 1 ≤ r ∧ (1 + A * r) ^ (1 / (n : ℝ)) ≤ r := by
  refine ⟨A + 2, by linarith, by linarith, ?_⟩
  have hr_nonneg : (0:ℝ) ≤ A + 2 := by linarith
  have hpow_ge_sq : (A + 2) ^ 2 ≤ (A + 2) ^ n := by
    have hbase : (1:ℝ) ≤ A + 2 := by linarith
    exact pow_le_pow_right₀ hbase hn
  have hpoly : 1 + A * (A + 2) ≤ (A + 2) ^ n := by nlinarith [hpow_ge_sq]
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hrpow_eq : ((A + 2) ^ n : ℝ) ^ (1 / (n : ℝ)) = A + 2 := by
    rw [← Real.rpow_natCast (A + 2) n, ← Real.rpow_mul hr_nonneg, mul_one_div,
      div_self hn_ne, Real.rpow_one]
  calc (1 + A * (A + 2)) ^ (1 / (n : ℝ))
      ≤ ((A + 2) ^ n : ℝ) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpoly (by positivity)
    _ = A + 2 := hrpow_eq
end RamanujanNested
