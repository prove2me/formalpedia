-- Prove2me | solution 1 for MatroidHStarCore.ulc_transfer_weighted
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:41:57.141765+00:00
-- url     : https://prove2.me/submissions/63cd0890-70a3-449f-a43a-d01542e800cc

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_c1.hex_7a.Thm_MatroidHStarCore_int_sq_nonneg
import Theorems.hex_10.hex_f7.Thm_MatroidHStarCore_ulc_transfer_ratio_ineq

open MatroidHStarCore

theorem solution
    (Ap Ac An Bp Bc Bn lam Wl Wr : Int)
    (hAp : 0 < Ap) (hAc : 0 < Ac) (hAn : 0 < An)
    (hBn : 0 ≤ Bn) (hlam : 0 ≤ lam) (hWl : 0 ≤ Wl)
    (hAp_rem : 0 ≤ Ap - lam * Bp)
    (hAn_rem : 0 ≤ An - lam * Bn)
    (hratio : 2 * Bc * Ap ≤ Bp * Ac)
    (hulc : Ap * An * Wr ≤ Ac * Ac * Wl) :
    (Ap - lam * Bp) * (An - lam * Bn) * Wr ≤ (Ac - lam * Bc) * (Ac - lam * Bc) * Wl := by
  have hbase := ulc_transfer_ratio_ineq Ap Ac An Bp Bc Bn lam
    (by omega) (by omega) (by omega) hBn hlam hAp_rem hratio
  have hpos : 0 < Ac * Ac * (Ap * An) :=
    Int.mul_pos (Int.mul_pos hAc hAc) (Int.mul_pos hAp hAn)
  by_cases hWr : 0 ≤ Wr
  · have hstep1 : (Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn))) * (Ap * An * Wr) ≤
        ((Ac - lam * Bc) * (Ac - lam * Bc) * (Ap * An)) * (Ac * Ac * Wl) := by
      have hm1 : (Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn))) * (Ap * An * Wr) ≤
          (Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn))) * (Ac * Ac * Wl) := by
        apply Int.mul_le_mul_of_nonneg_left hulc
        exact Int.mul_nonneg (int_sq_nonneg Ac) (Int.mul_nonneg hAp_rem hAn_rem)
      have hm2 : (Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn))) * (Ac * Ac * Wl) ≤
          ((Ac - lam * Bc) * (Ac - lam * Bc) * (Ap * An)) * (Ac * Ac * Wl) := by
        apply Int.mul_le_mul_of_nonneg_right hbase
        exact Int.mul_nonneg (int_sq_nonneg Ac) hWl
      exact Int.le_trans hm1 hm2
    have hL : (Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn))) * (Ap * An * Wr) =
        ((Ap - lam * Bp) * (An - lam * Bn) * Wr) * (Ac * Ac * (Ap * An)) := by ac_rfl
    have hR : ((Ac - lam * Bc) * (Ac - lam * Bc) * (Ap * An)) * (Ac * Ac * Wl) =
        ((Ac - lam * Bc) * (Ac - lam * Bc) * Wl) * (Ac * Ac * (Ap * An)) := by ac_rfl
    rw [hL, hR] at hstep1
    by_cases hres : (Ap - lam * Bp) * (An - lam * Bn) * Wr ≤ (Ac - lam * Bc) * (Ac - lam * Bc) * Wl
    · exact hres
    · exfalso
      have hgt : (Ac - lam * Bc) * (Ac - lam * Bc) * Wl < (Ap - lam * Bp) * (An - lam * Bn) * Wr := by omega
      have hmul := Int.mul_lt_mul_of_pos_right hgt hpos
      omega
  · have hL0 : (Ap - lam * Bp) * (An - lam * Bn) * Wr ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg hAp_rem hAn_rem) (by omega)
    have hR0 : 0 ≤ (Ac - lam * Bc) * (Ac - lam * Bc) * Wl :=
      Int.mul_nonneg (int_sq_nonneg (Ac - lam * Bc)) hWl
    omega
