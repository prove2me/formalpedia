-- Prove2me | solution 1 for RamanujanNested.primeCoeffN_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:00:16.539811+00:00
-- url     : https://prove2.me/submissions/14756035-006e-4e61-a8cf-34deb8b03640

module
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_a5.hex_61.Def_RamanujanNested_PrimeChainNthRoot
public import Theorems.hex_8c.hex_b3.Thm_RamanujanNested_rollUpN_geomBounded
public import Theorems.hex_52.hex_5e.Thm_RamanujanNested_primeCoeff_le_pow
public import Theorems.hex_48.hex_79.Thm_RamanujanNested_primeCoeff_nonneg


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) (d : ℕ) :
    0 ≤ rollUpN n primeCoeff 1 d ∧ rollUpN n primeCoeff 1 d ≤ 17 := by
  have hr : (1 : ℝ) < 4 := by norm_num
  have hA : (0 : ℝ) ≤ 17 := by norm_num
  have hAr : (1 : ℝ) ≤ 17 * (17 - (4 : ℝ) ^ 2) := by norm_num
  have hle : ∀ k, primeCoeff k ≤ (4 : ℝ) ^ (0 + k) := by
    intro k; simpa using primeCoeff_le_pow k
  have hT : (1 : ℝ) ≤ 17 * (4 : ℝ) ^ (0 : ℕ) := by norm_num
  have h := rollUpN_geomBounded n hn hr hA hAr d 0 primeCoeff 1 primeCoeff_nonneg hle
    (by norm_num) hT
  simpa using h
end RamanujanNested
