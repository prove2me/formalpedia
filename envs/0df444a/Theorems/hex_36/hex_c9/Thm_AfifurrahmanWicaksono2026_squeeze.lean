-- Prove2me | Theorems.hex_36.hex_c9.Thm_AfifurrahmanWicaksono2026_squeeze
-- name    : AfifurrahmanWicaksono2026.squeeze
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:19:43.528969+00:00
-- url     : https://prove2.me/theorems/36c955e1-5386-5d5d-9556-07cde1021d59
-- title:
--   The squeeze for P_2(H; a)
-- statement:
--   If |a| < H then P_2(H - |a|; 0) <= P_2(H; a) <= P_2(H + |a|; 0).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Proof of Theorem 1.7, eqn:squeeze

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem squeeze (H : ℕ) (α : ℤ) (h : α.natAbs < H) :
    P2 (H - α.natAbs) 0 ≤ P2 H α ∧ P2 H α ≤ P2 (H + α.natAbs) 0 := by
  sorry

end AfifurrahmanWicaksono2026
