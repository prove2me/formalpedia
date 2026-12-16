-- Prove2me | Theorems.hex_40.hex_bd.Thm_AfifurrahmanWicaksono2026_SL2_charpoly
-- name    : AfifurrahmanWicaksono2026.SL2_charpoly
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:19:54.3411+00:00
-- url     : https://prove2.me/theorems/40bd4750-8c2e-5e03-9342-5085b9593c33
-- title:
--   Nondiagonalizable matrices in SL_2(Z) have characteristic polynomial (x -+ 1)^2
-- statement:
--   If A in M_2(Z) has determinant 1 and is not diagonalizable, its characteristic polynomial is (x - 1)^2 or (x + 1)^2.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Proof of Corollary 1.5

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem SL2_charpoly (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1)
    (hA : ¬ IsDiagonalizableC A) :
    A.charpoly = (X - C 1) ^ 2 ∨ A.charpoly = (X - C (-1)) ^ 2 := by
  sorry

end AfifurrahmanWicaksono2026
