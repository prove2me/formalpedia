-- Prove2me | solution 1 for Erdos274.DivisorWeight.W_fib_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:20.508231+00:00
-- url     : https://prove2.me/submissions/e335f390-c38b-41c7-8a15-28ac7f6209b1

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_57.hex_c5.Thm_Erdos274_DivisorWeight_one_sub_ratio_inv
public import Theorems.hex_f4.hex_1e.Thm_Erdos274_DivisorWeight_coe_one_sub_ratioN
public import Theorems.hex_38.hex_9f.Thm_Erdos274_DivisorWeight_vec_le_iff
public import Theorems.hex_d5.hex_41.Thm_Erdos274_DivisorWeight_primeFactors_div
public import Theorems.hex_bc.hex_7e.Thm_Erdos274_DivisorWeight_W_fib
public import Theorems.hex_0c.hex_a0.Thm_Erdos274_DivisorWeight_w_vec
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
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi
namespace Erdos274.DivisorWeight
theorem _root_.solution {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) :
    W (ratio q) (fib (vec q n) (vec q e)) =
      (((PiN q * (n / e).totient / n : ℝ≥0)) : ℝ≥0∞) := by
  have hle : vec q e ≤ vec q n := (vec_le_iff (hn.of_dvd he) hn.1).mpr he
  rw [W_fib hle, w_vec hq hqi (hn.of_dvd he)]
  have hite : ∀ i, (if vec q e i < vec q n i then 1 else (1 - ratio q i)⁻¹) =
      (((if vec q e i < vec q n i then 1 else (1 - ratioN q i)⁻¹ : ℝ≥0)) : ℝ≥0∞) := fun i ↦ by
    split_ifs
    · rfl
    · exact one_sub_ratio_inv hq i
  simp only [hite]
  rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]
  -- the identity in `ℝ`
  set m := n / e with hm
  have he0 : e ≠ 0 := (hn.of_dvd he).1
  have hnem : n = e * m := (Nat.mul_div_cancel' he).symm
  have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hnem; exact hn.1 hnem
  have hx : ∀ i, (1 : ℝ) - (q i : ℝ)⁻¹ ≠ 0 := fun i ↦ by
    have : (1 : ℝ) < q i := by exact_mod_cast (hq i).one_lt
    have : (q i : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
    linarith
  have hφ : (m.totient : ℝ) =
      m * ∏ i ∈ Finset.univ.filter fun i ↦ vec q e i < vec q n i, (1 - (q i : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    push_cast at h
    rw [h, primeFactors_div hn he, Finset.prod_image fun i _ j _ hij ↦ hqi hij]
  have hsplit : ∏ i, (if vec q e i < vec q n i then (1 : ℝ) else (1 - (q i : ℝ)⁻¹)⁻¹) =
      (∏ i, (1 - (q i : ℝ)⁻¹)⁻¹) *
        ∏ i ∈ Finset.univ.filter fun i ↦ vec q e i < vec q n i, (1 - (q i : ℝ)⁻¹) := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [inv_mul_cancel₀ (hx i)]
    · rw [mul_one]
  have hprod : ∀ i, (((if vec q e i < vec q n i then 1 else (1 - ratioN q i)⁻¹ : ℝ≥0)) : ℝ) =
      if vec q e i < vec q n i then (1 : ℝ) else (1 - (q i : ℝ)⁻¹)⁻¹ := fun i ↦ by
    split_ifs
    · rfl
    · rw [NNReal.coe_inv, coe_one_sub_ratioN hq]
  simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_prod, NNReal.coe_div, hprod,
    NNReal.coe_natCast, PiN, coe_one_sub_ratioN hq]
  rw [hsplit, hφ, hnem]
  push_cast
  have he0' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
  have hm0' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  field_simp
end Erdos274.DivisorWeight
