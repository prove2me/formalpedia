-- Prove2me | solution 1 for Erdos274.DivisorWeight.W_up_heads
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:37.625602+00:00
-- url     : https://prove2.me/submissions/9068fa20-b23e-405d-8321-6244fea6989f

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_eb.hex_b6.Thm_Erdos274_DivisorWeight_W_eq_sum_fib
public import Theorems.hex_cb.hex_45.Thm_Erdos274_DivisorWeight_W_fib_vec
public import Theorems.hex_61.hex_eb.Thm_Erdos274_DivisorWeight_sum_totient_heads
public import Theorems.hex_1a.hex_bb.Thm_Erdos274_DivisorWeight_up_inter_fib
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi
namespace Erdos274.DivisorWeight
theorem _root_.solution {n : ℕ} (hn : Smooth q n) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n) :
    W (ratio q) (up (H.image (vec q) : Set (ι → ℕ))) =
      (PiN q : ℝ≥0∞) * (divisorMass (H.image (n / ·)) : ℝ≥0∞) / n := by
  classical
  rw [W_eq_sum_fib hq hqi hn, ← sum_totient_heads hn.1 H hH]
  have hterm : ∀ e ∈ n.divisors,
      W (ratio q) (up (H.image (vec q) : Set (ι → ℕ)) ∩ fib (vec q n) (vec q e)) =
        (PiN q : ℝ≥0∞) *
          (((if ∃ h ∈ H, h ∣ e then (n / e).totient else 0 : ℕ)) : ℝ≥0∞) / n := by
    intro e he
    have hed := Nat.dvd_of_mem_divisors he
    rw [up_inter_fib hn hed H hH]
    split_ifs
    · rw [W_fib_vec hq hqi hn hed, ENNReal.coe_div (by exact_mod_cast hn.1), ENNReal.coe_mul]
      simp
    · simp
  rw [Finset.sum_congr rfl hterm, Nat.cast_sum]
  simp only [ENNReal.div_eq_inv_mul, Finset.mul_sum]
end Erdos274.DivisorWeight
