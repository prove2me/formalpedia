-- Prove2me | Theorems.hex_46.hex_7c.Thm_CJLT2026_Phi_key
-- name    : CJLT2026.Phi_key
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T19:23:13.130943+00:00
-- url     : https://prove2.me/theorems/467c12f2-410a-52b3-af7c-4a92a31e80f0
-- title:
--   Key inequality y <= Phi(y) + 2y sqrt(-Phi'(y))
-- statement:
--   For y in [0, 1], y <= Phi(y) + 2 y sqrt(-PhiDeriv(y)).
-- source:
--   Z. Chen, Y. Jin, P. Lu and Z. G. Tang, The Price of Anarchy for First-Price Auctions: A Short Proof of the 1 - 1/e^2 Lower Bound, arXiv:2612.20236 (2026), Proof of Lemma 2

import Definitions.hex_92.hex_67.Def_CJLT2026_Defs
import Mathlib

namespace CJLT2026

open Real MeasureTheory

theorem Phi_key (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    y ≤ Phi y + 2 * y * sqrt (-PhiDeriv y) := by
  sorry

end CJLT2026
