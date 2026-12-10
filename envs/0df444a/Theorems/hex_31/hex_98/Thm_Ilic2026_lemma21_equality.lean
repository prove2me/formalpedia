-- Prove2me | Theorems.hex_31.hex_98.Thm_Ilic2026_lemma21_equality
-- name    : Ilic2026.lemma21_equality
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:59:22.417469+00:00
-- url     : https://prove2.me/theorems/3198ce40-34d2-53f6-82fb-639ed5b4066f
-- title:
--   Lemma 2.1: equality cases
-- statement:
--   For real $x,y\ge\lambda>0$: $2/(x+y)=1/\max\{x,y\}$ iff $x=y$, and $1/\max\{x,y\}=1/x+1/y-1/\lambda$ iff $\min\{x,y\}=\lambda$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Lemma 2.1

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem lemma21_equality (x y l : ℝ) (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    (2 / (x + y) = 1 / max x y ↔ x = y) ∧ (1 / max x y = 1 / x + 1 / y - 1 / l ↔ min x y = l) := by sorry

end Ilic2026
