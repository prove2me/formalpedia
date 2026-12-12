-- Prove2me | solution 1 for MatroidHStarCore.ulc_transfer_boundary_k_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:38:05.912909+00:00
-- url     : https://prove2.me/submissions/ddeb76fb-85f2-4da6-a1e0-361bfd0e43ea

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution
    (Ap Ac An Bp lam Wl Wr : Int)
    (hAn : 0 ≤ An) (hBp : 0 ≤ Bp) (hlam : 0 ≤ lam) (hWr : 0 ≤ Wr)
    (hulc : Ap * An * Wr ≤ Ac * Ac * Wl) :
    (Ap - lam * Bp) * An * Wr ≤ Ac * Ac * Wl := by
  have : 0 ≤ lam * Bp * An * Wr := by positivity
  nlinarith
