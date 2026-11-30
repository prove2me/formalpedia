-- Prove2me | solution 1 for RamanujanNested.primeCoeff_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:00:59.16085+00:00
-- url     : https://prove2.me/submissions/219ee27b-4295-4e3f-b86e-90c55b1b0b86

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Theorems.hex_48.hex_79.Thm_RamanujanNested_primeCoeff_nonneg
public import Theorems.hex_52.hex_5e.Thm_RamanujanNested_primeCoeff_le_pow
public import Theorems.hex_23.hex_ad.Thm_RamanujanNested_rollUp_geomBounded

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution (d : ℕ) :
    0 ≤ truncRadical primeCoeff d ∧ truncRadical primeCoeff d ≤ 17 := by
  have hr : (1 : ℝ) < 4 := by norm_num
  have hA : (0 : ℝ) ≤ 17 := by norm_num
  have hAr : (1 : ℝ) ≤ 17 * (17 - (4 : ℝ) ^ 2) := by norm_num
  have hle : ∀ k, primeCoeff k ≤ (4 : ℝ) ^ (0 + k) := by
    intro k; simpa using primeCoeff_le_pow k
  have hT : (1 : ℝ) ≤ 17 * (4 : ℝ) ^ (0 : ℕ) := by norm_num
  have h := rollUp_geomBounded hr hA hAr d 0 primeCoeff 1 primeCoeff_nonneg hle
    (by norm_num) hT
  simpa [truncRadical] using h
end RamanujanNested
