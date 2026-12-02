-- Prove2me | Theorems.hex_00.hex_19.Thm_Miyadera2026_H_exists
-- name    : Miyadera2026.H_exists
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:33:20.276581+00:00
-- url     : https://prove2.me/theorems/00196f98-f90e-5c7e-916c-7856ebb29d56
-- title:
--   Lemma 6.1: the Laurent polynomial H
-- statement:
--   For each $n$ and question $i$ there is exactly one finitely supported symmetric $h:\mathbb Z\to\mathbb Z$ with $[z^k]G_i=h(k-1)-h(k+1)$ for all $k$, i.e. $G_i(z)=(z-z^{-1})H_i(z)$; and $h(k)\ne0$ only when $k\equiv n+1\pmod2$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Lemma 6.1

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem H_exists (n : ℕ) (i : Fin n) :
    (∃! h : ℤ → ℤ, IsH n i h) ∧ ∀ h, IsH n i h → ∀ k, h k ≠ 0 → (k + n + 1) % 2 = 0 := by sorry

end Miyadera2026
