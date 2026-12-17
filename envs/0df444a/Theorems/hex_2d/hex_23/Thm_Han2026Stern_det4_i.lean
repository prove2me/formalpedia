-- Prove2me | Theorems.hex_2d.hex_23.Thm_Han2026Stern_det4_i
-- name    : Han2026Stern.det4_i
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:47:16.022684+00:00
-- url     : https://prove2.me/theorems/2d23569a-28cd-5492-a947-68635bc626ac
-- title:
--   Lemma 2.2(i): det(A + 2B) = det A + 2 tr(adj(A) B) mod 4
-- statement:
--   For integer square matrices A and B of any order, det(A + 2B) is congruent modulo 4 to det A + 2 trace(adj(A) B).
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Lemma 2.2(i) (lem:det4)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem det4_i {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    (A + 2 • B).det ≡ A.det + 2 * (A.adjugate * B).trace [ZMOD 4] := by
  sorry

end Han2026Stern
