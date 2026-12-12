-- Prove2me | solution 1 for Airr_86VV0F.OV97.equicorr_all_n_upper_envelope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:46:48.078548+00:00
-- url     : https://prove2.me/submissions/b53cfaa4-e114-4b11-b40e-968fa11d425a

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_5f.hex_16.Thm_Airr_86VV0F_OV97_denU_pos
import Theorems.hex_75.hex_bd.Thm_Airr_86VV0F_OV97_int_pow_pos
import Theorems.hex_f9.hex_cc.Thm_Airr_86VV0F_OV97_scaledI_two_step
import Theorems.hex_96.hex_d4.Thm_Airr_86VV0F_OV97_upper_defect_quad_pos
import Theorems.hex_6c.hex_58.Thm_Airr_86VV0F_OV97_upper_envelope_step_defect

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Int) (hn : 4 ≤ n) :
    ∀ m : Nat, (m : Int) ≤ n - 2 → scaledI n m * denU n m ≤ n ^ m * numU n m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmn
    match m with
    | 0 =>
      simp only [scaledI, Int.pow_zero, Int.one_mul, numU, denU, Int.ofNat_zero, Int.add_zero, Int.mul_zero]; omega
    | 1 =>
      have hsc1 : scaledI n 1 = n - 1 := by simp [scaledI, Int.pow_one]
      rw [hsc1, Int.pow_one]
      unfold numU denU
      have h1 : (n - 1) * ((n + ((1 : Nat) : Int)) * (3 * n + 3 * ((1 : Nat) : Int) - 2) + 3 * ((1 : Nat) : Int)) + 4 =
          n * (n * (3 * n + 3 * ((1 : Nat) : Int) - 2)) := by
        have e : 3 * n + 3 * ((1 : Nat) : Int) - 2 = 3 * n + 1 := by omega
        have e1 : n + ((1 : Nat) : Int) = n + 1 := by omega
        have e2 : 3 * ((1 : Nat) : Int) = 3 := by omega
        rw [e, e1, e2]
        have h3n : n * (3 * n) = 3 * (n * n) := by ac_rfl
        have p1 : (n + 1) * (3 * n + 1) + 3 = 3 * (n * n) + 4 * n + 4 := by
          rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, h3n]; omega
        have p2 : (n - 1) * (3 * (n * n) + 4 * n + 4) = 3 * (n * (n * n)) + n * n - 4 := by
          have c1 : n * (3 * (n * n)) = 3 * (n * (n * n)) := by ac_rfl
          have c2 : n * (4 * n) = 4 * (n * n) := by ac_rfl
          rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add, c1, c2]; omega
        have p3 : n * (n * (3 * n + 1)) = 3 * (n * (n * n)) + n * n := by
          have c1 : n * (3 * (n * n)) = 3 * (n * (n * n)) := by ac_rfl
          rw [Int.mul_add n (3 * n) 1, Int.mul_one, h3n, Int.mul_add n, c1]
        rw [p1, p2, p3]; omega
      omega
    | k + 2 =>
      have hprev : scaledI n k * denU n k ≤ n ^ k * numU n k := ih k (by omega) (by omega)
      have h2 := scaledI_two_step n k
      have hd_curr : 0 < denU n (k + 2 : Nat) := denU_pos n (k + 2 : Nat) hn (by omega)
      have hd_prev : 0 < denU n k := denU_pos n k hn (by omega)
      have hpow : 0 < n ^ k := int_pow_pos (by omega) k
      have hmul_prev :
          ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (scaledI n k * denU n k) * denU n (k + 2 : Nat) ≤
          ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (n ^ k * numU n k) * denU n (k + 2 : Nat) := by
        have hc : 0 ≤ ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) := Int.mul_nonneg (by omega) (by omega)
        exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hprev hc) (by omega)
      have hdef := upper_envelope_step_defect n (k + 2 : Nat)
      have hsub : ((k + 2 : Nat) : Int) - 2 = (k : Int) := by omega
      have hsub1 : ((k + 2 : Nat) : Int) - 1 = ((k + 1 : Nat) : Int) := by omega
      rw [hsub, hsub1] at hdef
      have hquad := upper_defect_quad_pos n (k + 2 : Nat) (by omega) hmn
      have hdef_pos : 0 < 2 * ((k + 2 : Nat) : Int) * n *
          (6 * (n * n) - 9 * (((k + 2 : Nat) : Int) * n) + 3 * (((k + 2 : Nat) : Int) * ((k + 2 : Nat) : Int)) -
           7 * n + ((k + 2 : Nat) : Int)) :=
        Int.mul_pos (Int.mul_pos (by omega) (by omega)) hquad
      have hstep :
          (n * n - ((k + 2 : Nat) : Int) * n) * denU n (k + 2 : Nat) * denU n k +
          ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * numU n k * denU n (k + 2 : Nat) ≤
          n * n * numU n (k + 2 : Nat) * denU n k := by omega
      have hstep_pow := Int.mul_le_mul_of_nonneg_left hstep (by omega : 0 ≤ n ^ k)
      have hpow2 : n ^ (k + 2) = n ^ k * (n * n) := by rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc]
      have hpow1 : n ^ (k + 1) = n ^ k * n := by rw [Int.pow_succ]
      have hcomb :
          (scaledI n (k + 2) * denU n (k + 2 : Nat)) * denU n k ≤
          (n ^ (k + 2) * numU n (k + 2 : Nat)) * denU n k := by
        rw [h2]
        have rhs_eq : (n ^ (k + 2) * numU n (k + 2 : Nat)) * denU n k =
            n ^ k * (n * n * numU n (k + 2 : Nat) * denU n k) := by rw [hpow2]; ac_rfl
        have lhs_eq :
            ((n ^ (k + 2) - ((k + 2 : Nat) : Int) * n ^ (k + 1) +
              ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * scaledI n k) *
             denU n (k + 2 : Nat)) * denU n k =
            n ^ k * ((n * n - ((k + 2 : Nat) : Int) * n) * denU n (k + 2 : Nat) * denU n k) +
            ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (scaledI n k * denU n k) * denU n (k + 2 : Nat) := by
          rw [Int.add_mul, Int.add_mul, hpow2, hpow1]
          have p1 : (n ^ k * (n * n) - ((k + 2 : Nat) : Int) * (n ^ k * n)) * denU n (k + 2 : Nat) * denU n k =
              n ^ k * ((n * n - ((k + 2 : Nat) : Int) * n) * denU n (k + 2 : Nat) * denU n k) := by
            have pa : n ^ k * (n * n) - ((k + 2 : Nat) : Int) * (n ^ k * n) =
                n ^ k * (n * n - ((k + 2 : Nat) : Int) * n) := by rw [Int.mul_sub]; congr 1; ac_rfl
            rw [pa]; ac_rfl
          have p2 : ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * scaledI n k * denU n (k + 2 : Nat) * denU n k =
              ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (scaledI n k * denU n k) * denU n (k + 2 : Nat) := by ac_rfl
          rw [p1, p2]
        have mid_eq :
            n ^ k * (((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * numU n k * denU n (k + 2 : Nat)) =
            ((k + 2 : Nat) : Int) * ((k + 1 : Nat) : Int) * (n ^ k * numU n k) * denU n (k + 2 : Nat) := by ac_rfl
        rw [lhs_eq, rhs_eq]; rw [Int.mul_add] at hstep_pow; rw [mid_eq] at hstep_pow; omega
      rcases Int.le_total (scaledI n (k + 2) * denU n (k + 2 : Nat)) (n ^ (k + 2) * numU n (k + 2 : Nat)) with hok | hbad
      · exact hok
      · have hgt : n ^ (k + 2) * numU n (k + 2 : Nat) = scaledI n (k + 2) * denU n (k + 2 : Nat) ∨
                   n ^ (k + 2) * numU n (k + 2 : Nat) < scaledI n (k + 2) * denU n (k + 2 : Nat) := by omega
        rcases hgt with heq | hlt
        · omega
        · have hsub_pos := Int.mul_pos (by omega : 0 < scaledI n (k + 2) * denU n (k + 2 : Nat) - n ^ (k + 2) * numU n (k + 2 : Nat)) hd_prev
          rw [Int.sub_mul] at hsub_pos; omega
