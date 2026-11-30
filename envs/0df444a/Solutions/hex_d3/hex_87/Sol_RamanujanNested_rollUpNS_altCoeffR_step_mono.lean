-- Prove2me | solution 1 for RamanujanNested.rollUpNS_altCoeffR_step_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:00:46.529326+00:00
-- url     : https://prove2.me/submissions/b84a2c23-aeab-4a1b-b94f-f4eb381474c9

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_d9.hex_c9.Thm_RamanujanNested_altSum_nonneg
public import Theorems.hex_89.hex_85.Thm_RamanujanNested_altSum_shift_ge_one
public import Theorems.hex_35.hex_71.Thm_RamanujanNested_rollUpNS_succ
public import Theorems.hex_34.hex_66.Thm_RamanujanNested_rollUpNS_altCoeffR_bounded

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (N : ℝ), 2 ≤ N →
      rollUpNS n (altCoeffR n N) 1 d ≤ rollUpNS n (altCoeffR n N) 1 (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro N hN
    rw [rollUpNS_succ]
    have h0 : rollUpNS n (fun k => altCoeffR n N (k + 1)) 1 0 = (1 : ℝ) := rfl
    rw [h0]
    have ha1_eq : altCoeffR n N 1 = altSum n N := by
      unfold altCoeffR; congr 1; push_cast; ring
    have hkey := altSum_shift_ge_one hn hN
    have hradicand : (-1 : ℝ) ^ n + altCoeffR n N 1 * 1 = (-1 : ℝ) ^ n + altSum n N := by
      rw [ha1_eq]; ring
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / (n : ℝ)) := (Real.one_rpow _).symm
      _ ≤ ((-1 : ℝ) ^ n + altCoeffR n N 1 * 1) ^ (1 / (n : ℝ)) := by
          apply Real.rpow_le_rpow (by norm_num) _ (by positivity)
          rw [hradicand]; exact hkey
  | succ m ih =>
    intro N hN
    have hN1 : 2 ≤ N + 1 := by linarith
    have hshift : (fun k => altCoeffR n N (k + 1)) = altCoeffR n (N + 1) := by
      funext k; unfold altCoeffR; congr 1; push_cast; ring
    rw [rollUpNS_succ, rollUpNS_succ, hshift]
    have ha1_eq : altCoeffR n N 1 = altSum n N := by
      unfold altCoeffR; congr 1; push_cast; ring
    have ha1_nonneg : 0 ≤ altCoeffR n N 1 := by
      rw [ha1_eq]; exact altSum_nonneg (by linarith : (1 : ℝ) ≤ N)
    have hstep := ih (N + 1) hN1
    have hmul : altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) 1 m ≤
        altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) 1 (m + 1) :=
      mul_le_mul_of_nonneg_left hstep ha1_nonneg
    have hradicand_le :
        (-1 : ℝ) ^ n + altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) 1 m ≤
        (-1 : ℝ) ^ n + altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) 1 (m + 1) := by
      linarith
    have hb := rollUpNS_altCoeffR_bounded hn m (N + 1) 1 hN1 (le_refl 1) (by linarith)
    have hkey := altSum_shift_ge_one hn hN
    have hmul2 : altCoeffR n N 1 * 1 ≤ altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) 1 m :=
      mul_le_mul_of_nonneg_left hb.1 ha1_nonneg
    have hradicand_nonneg :
        (0 : ℝ) ≤ (-1 : ℝ) ^ n + altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) 1 m := by
      rw [ha1_eq] at hmul2 ⊢
      linarith [hmul2, hkey]
    exact Real.rpow_le_rpow hradicand_nonneg hradicand_le (by positivity)
end RamanujanNested
