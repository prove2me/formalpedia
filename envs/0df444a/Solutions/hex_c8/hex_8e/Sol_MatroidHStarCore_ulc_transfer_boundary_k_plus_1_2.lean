-- Prove2me | solution 2 for MatroidHStarCore.ulc_transfer_boundary_k_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:42:13.822159+00:00
-- url     : https://prove2.me/submissions/f5652d32-b045-4b1e-8726-0f491cc2159f

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution
    (Ap Ac An Bp lam Wl Wr : Int)
    (hAn : 0 ≤ An) (hBp : 0 ≤ Bp) (hlam : 0 ≤ lam) (hWr : 0 ≤ Wr)
    (hulc : Ap * An * Wr ≤ Ac * Ac * Wl) :
    (Ap - lam * Bp) * An * Wr ≤ Ac * Ac * Wl := by
  have h1 : Ap - lam * Bp ≤ Ap := by
    have : 0 ≤ lam * Bp := Int.mul_nonneg hlam hBp
    omega
  have h2 : (Ap - lam * Bp) * (An * Wr) ≤ Ap * (An * Wr) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hAn hWr)
  have h3 : Ap * (An * Wr) ≤ Ac * Ac * Wl := by
    rw [← Int.mul_assoc Ap An Wr]
    exact hulc
  rw [Int.mul_assoc]
  exact Int.le_trans h2 h3
