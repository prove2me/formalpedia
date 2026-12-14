-- Prove2me | Theorems.hex_1b.hex_ba.Thm_ManjiJung2026RS_theorem_1_simple
-- name    : ManjiJung2026RS.theorem_1_simple
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:24.757905+00:00
-- url     : https://prove2.me/theorems/1bba49b9-d67f-521f-9f4e-8d421ccaeb5d
-- title:
--   Theorem 1: all real roots of P_n are simple
-- statement:
--   For every n, every real root of P_n has multiplicity one.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Theorem 1

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem theorem_1_simple (n : ℕ) (y : ℝ) (hy : (P n).IsRoot y) :
    (P n).rootMultiplicity y = 1 := by
  sorry

end ManjiJung2026RS
