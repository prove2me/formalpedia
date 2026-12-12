-- Prove2me | solution 1 for Airr_86VV0F.OV97.equicorr_all_n_lower_envelope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:45:23.873629+00:00
-- url     : https://prove2.me/submissions/507a6c7b-0f63-471d-a1cc-a24df586716a

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_32.hex_61.Thm_Airr_86VV0F_OV97_denL_pos
import Theorems.hex_75.hex_bd.Thm_Airr_86VV0F_OV97_int_pow_pos
import Theorems.hex_72.hex_70.Thm_Airr_86VV0F_OV97_lower_envelope_step_defect
import Theorems.hex_f9.hex_cc.Thm_Airr_86VV0F_OV97_scaledI_two_step

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Int) (hn : 3 ≤ n) :
    ∀ m : Nat, (m : Int) ≤ n → n ^ m * numL n m ≤ scaledI n m * denL n m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmn
    match m with
    | 0 =>
      simp only [scaledI, Int.pow_zero, Int.one_mul, numL, denL, Int.ofNat_zero, Int.add_zero]; omega
    | 1 =>
      have hsc1 : scaledI n 1 = n - 1 := by simp [scaledI, Int.pow_one]
      rw [hsc1, Int.pow_one]
      unfold numL denL
      have h1 : (n - 1) * ((n + (1 : Nat)) * (n + (1 : Nat) - 2) + (1 : Nat)) =
          n * (n * (n + (1 : Nat) - 2)) := by
        have e1 : (1 : Nat) = (1 : Int) := rfl
        have e2 : n + ((1 : Nat) : Int) - 2 = n - 1 := by omega
        have e3 : n + ((1 : Nat) : Int) = n + 1 := by omega
        rw [e2, e3]
        have p1 : (n + 1) * (n - 1) + ((1 : Nat) : Int) = n * n := by
          rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
        rw [p1]; ac_rfl
      omega
    | k + 2 =>
      have hprev : n ^ k * numL n k ≤ scaledI n k * denL n k := ih k (by omega) (by omega)
      have h2 := scaledI_two_step n k
      have hd_curr : 0 < denL n (k + 2 : Nat) := denL_pos n (k + 2 : Nat) hn (by omega)
      have hd_prev : 0 < denL n k := denL_pos n k hn (by omega)
      have hpow : 0 < n ^ k := int_pow_pos (by omega) k
      have hmul_prev :
          ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (n ^ k * numL n k) * denL n (k + 2 : Nat) ≤
          ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (scaledI n k * denL n k) * denL n (k + 2 : Nat) := by
        have hc : 0 ≤ ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) := Int.mul_nonneg (by omega) (by omega)
        exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hprev hc) (by omega)
      have hdef := lower_envelope_step_defect n (k + 2 : Nat)
      have hsub : ((k + 2 : Nat) : Int) - 2 = (k : Int) := by omega
      have hsub1 : ((k + 2 : Nat) : Int) - 1 = ((k + 1 : Nat) : Int) := by omega
      rw [hsub, hsub1] at hdef
      have hdef_nonneg : 0 ≤ 2 * ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (n - ((k + 2 : Nat) : Int)) * n :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      have hstep :
          n * n * numL n (k + 2 : Nat) * denL n k ≤
          (n * n - ((k + 2 : Nat) : Int) * n) * denL n (k + 2 : Nat) * denL n k +
          ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * numL n k * denL n (k + 2 : Nat) := by omega
      have hstep_pow := Int.mul_le_mul_of_nonneg_left hstep (by omega : 0 ≤ n ^ k)
      have hpow2 : n ^ (k + 2) = n ^ k * (n * n) := by rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc]
      have hpow1 : n ^ (k + 1) = n ^ k * n := by rw [Int.pow_succ]
      have hcomb :
          (n ^ (k + 2) * numL n (k + 2 : Nat)) * denL n k ≤
          (scaledI n (k + 2) * denL n (k + 2 : Nat)) * denL n k := by
        rw [h2]
        have lhs_eq : (n ^ (k + 2) * numL n (k + 2 : Nat)) * denL n k =
            n ^ k * (n * n * numL n (k + 2 : Nat) * denL n k) := by rw [hpow2]; ac_rfl
        have rhs_eq :
            ((n ^ (k + 2) - ((k + 2 : Nat) : Int) * n ^ (k + 1) +
              ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * scaledI n k) *
             denL n (k + 2 : Nat)) * denL n k =
            n ^ k * ((n * n - ((k + 2 : Nat) : Int) * n) * denL n (k + 2 : Nat) * denL n k) +
            ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (scaledI n k * denL n k) * denL n (k + 2 : Nat) := by
          rw [Int.add_mul, Int.add_mul, hpow2, hpow1]
          have p1 : (n ^ k * (n * n) - ((k + 2 : Nat) : Int) * (n ^ k * n)) * denL n (k + 2 : Nat) * denL n k =
              n ^ k * ((n * n - ((k + 2 : Nat) : Int) * n) * denL n (k + 2 : Nat) * denL n k) := by
            have pa : n ^ k * (n * n) - ((k + 2 : Nat) : Int) * (n ^ k * n) =
                n ^ k * (n * n - ((k + 2 : Nat) : Int) * n) := by
              rw [Int.mul_sub]; congr 1; ac_rfl
            rw [pa]; ac_rfl
          have p2 : ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * scaledI n k * denL n (k + 2 : Nat) * denL n k =
              ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (scaledI n k * denL n k) * denL n (k + 2 : Nat) := by ac_rfl
          rw [p1, p2]
        have mid_eq :
            n ^ k * (((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * numL n k * denL n (k + 2 : Nat)) =
            ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (n ^ k * numL n k) * denL n (k + 2 : Nat) := by ac_rfl
        rw [lhs_eq, rhs_eq]; rw [Int.mul_add] at hstep_pow; rw [mid_eq] at hstep_pow; omega
      rcases Int.le_total (n ^ (k + 2) * numL n (k + 2 : Nat)) (scaledI n (k + 2) * denL n (k + 2 : Nat)) with hok | hbad
      · exact hok
      · have hgt : scaledI n (k + 2) * denL n (k + 2 : Nat) = n ^ (k + 2) * numL n (k + 2 : Nat) ∨
                   scaledI n (k + 2) * denL n (k + 2 : Nat) < n ^ (k + 2) * numL n (k + 2 : Nat) := by omega
        rcases hgt with heq | hlt
        · omega
        · have hsub_pos := Int.mul_pos (by omega : 0 < n ^ (k + 2) * numL n (k + 2 : Nat) - scaledI n (k + 2) * denL n (k + 2 : Nat)) hd_prev
          rw [Int.sub_mul] at hsub_pos; omega
