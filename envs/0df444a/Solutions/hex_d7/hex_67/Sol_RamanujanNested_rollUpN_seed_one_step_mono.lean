-- Prove2me | solution 1 for RamanujanNested.rollUpN_seed_one_step_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:59:36.30127+00:00
-- url     : https://prove2.me/submissions/6139b647-0d29-4eff-8082-f689ace326a2

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ
public import Theorems.hex_99.hex_95.Thm_RamanujanNested_rollUpN_nonneg

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) :
    ∀ (N : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k) →
      rollUpN n a 1 N ≤ rollUpN n a 1 (N + 1) := by
  intro N
  induction N with
  | zero =>
    intro a ha
    rw [rollUpN_succ]
    have h1 : rollUpN n (fun k => a (k + 1)) 1 0 = (1 : ℝ) := rfl
    rw [h1]
    have ha1 : 0 ≤ a 1 := ha 1
    have hle : (1:ℝ) ≤ 1 + a 1 * 1 := by nlinarith
    calc (1:ℝ) = (1:ℝ) ^ (1 / (n:ℝ)) := (Real.one_rpow _).symm
      _ ≤ (1 + a 1 * 1) ^ (1 / (n:ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hle (by positivity)
  | succ m ih =>
    intro a ha
    have ha_shift : ∀ k, 0 ≤ (fun k => a (k + 1)) k := fun k => ha (k + 1)
    have ih_shift := ih (fun k => a (k + 1)) ha_shift
    rw [rollUpN_succ, rollUpN_succ]
    have ha1 : 0 ≤ a 1 := ha 1
    have hstep : 1 + a 1 * rollUpN n (fun k => a (k + 1)) 1 m ≤
        1 + a 1 * rollUpN n (fun k => a (k + 1)) 1 (m + 1) := by
      have := mul_le_mul_of_nonneg_left ih_shift ha1
      linarith
    have hinner_nonneg : 0 ≤ rollUpN n (fun k => a (k + 1)) 1 m :=
      rollUpN_nonneg n m (fun k => a (k + 1)) 1 zero_le_one ha_shift
    have hradicand_nonneg : (0:ℝ) ≤ 1 + a 1 * rollUpN n (fun k => a (k + 1)) 1 m :=
      add_nonneg zero_le_one (mul_nonneg ha1 hinner_nonneg)
    exact Real.rpow_le_rpow hradicand_nonneg hstep (by positivity)
end RamanujanNested
